import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
private theorem step_bind_run {α : Type} {m : SolanaM α} {k : α → SolanaM Unit} {s res : SvmState}
    (h : SolanaM.runEntry (m >>= k) s = (0, res)) :
    (∃ a sa, m s = .ok a sa ∧ SolanaM.runEntry (k a) sa = (0, res)) ∨
    (∃ c sa, m s = .err c sa ∧ c = 0 ∧ sa = res) := by
  unfold SolanaM.runEntry at h
  change (match (match m s with | .ok a sa => k a sa | .err c sa => .err c sa) with
    | .ok () s' => (0, s') | .err c s' => (c, s')) = (0, res) at h
  cases hm : m s with
  | ok a sa =>
    rw [hm] at h
    exact Or.inl ⟨a, sa, rfl, h⟩
  | err c sa =>
    rw [hm] at h
    cases h
    exact Or.inr ⟨0, res, rfl, rfl, rfl⟩

open LeanSVM LeanSVM.Verify in
private theorem require_run {p : Bool} {err : UInt64} (herr : err ≠ 0) {k : Unit → SolanaM Unit}
    {s res : SvmState} (h : SolanaM.runEntry (SolanaM.require p err >>= k) s = (0, res)) :
    p = true ∧ SolanaM.runEntry (k ()) s = (0, res) := by
  rcases step_bind_run h with ⟨_, sa, hreq, hk⟩ | ⟨c, sa, hreq, hc0, _⟩
  · unfold SolanaM.require SolanaM.pure SolanaM.fail at hreq
    by_cases hp : p = true
    · simp only [hp, ↓reduceIte, SvmStep.ok.injEq] at hreq
      obtain ⟨_, rfl⟩ := hreq
      exact ⟨hp, hk⟩
    · simp [hp] at hreq
  · unfold SolanaM.require SolanaM.pure SolanaM.fail at hreq
    by_cases hp : p = true
    · simp [hp] at hreq
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, SvmStep.err.injEq] at hreq
      exact absurd (hreq.1.trans hc0) herr

open LeanSVM LeanSVM.Verify in
private theorem rawLoadU64_run {p : Ptr} {k : UInt64 → SolanaM Unit} {s res : SvmState}
    (h : SolanaM.runEntry (rawLoadU64 p >>= k) s = (0, res)) :
    SolanaM.runEntry (k (s.readU64 p)) s = (0, res) := by
  rcases step_bind_run h with ⟨a, sa, hm, hk⟩ | ⟨c, sa, hm, _, _⟩
  · simp only [rawLoadU64, SvmStep.ok.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact hk
  · simp [rawLoadU64] at hm

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  unfold entrypoint Input.numAccounts at accepted
  have h1 := rawLoadU64_run accepted
  dsimp only at h1
  have ⟨hcnt, h2⟩ := require_run (by decide : Err.invalidArgument ≠ 0) h1
  have hcnt2 : state.readU64 input = 2 := by simpa using hcnt
  have hparse : ∃ a4 ixLen,
      SolanaM.runEntry (do
        let programId := a4 + 8 + ixLen
        SolanaM.require (ixLen == 24) Err.invalidInstructionData
        AccountView.requireNonDup (Input.firstAccount input)
        AccountView.requireNonDup authority
        AccountView.requireWritable (Input.firstAccount input)
        AccountView.requireSigner authority
        requireKeyEq (AccountView.ownerPtr (Input.firstAccount input)) programId Err.illegalOwner
        let size ← AccountView.dataLen (Input.firstAccount input)
        SolanaM.require (size == quotaSize) Err.invalidAccountData
        let operation ← loadU64 (a4 + 8) 0
        let first ← loadU64 (a4 + 8) 8
        let second ← loadU64 (a4 + 8) 16
        if operation == 1 then initializeQuota (Input.firstAccount input) authority first second
        else if operation == 2 then reserveQuota (Input.firstAccount input) authority first second
        else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    have hnc2 : ∃ a3, AccountView.nextCursor authority state = .ok a3 state := by
      unfold AccountView.nextCursor
      simp only [Bind.bind, SolanaM.bind, Pure.pure, rawLoadU8]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨a3, ha3⟩ := hnc2
    have hskip : Input.skipAccounts a3 0 state = .ok a3 state := by
      unfold Input.skipAccounts; simp [Pure.pure, SolanaM.pure]
    have hparse_ok : Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := a3 + 8, len := state.readU64 a3 }, a3 + 8 + state.readU64 a3) state := by
      unfold Input.parse2 Input.numAccounts
      simp [Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.require, SolanaM.pure, Pure.pure,
        hcnt2, second, ha3, hskip]
    rcases step_bind_run h2 with ⟨⟨q0, a1, ix, prog⟩, sa, hp, hk⟩ | ⟨c, sa, hp, _, _⟩
    · rw [hparse_ok] at hp
      simp only [SvmStep.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hp
      exact ⟨a3, state.readU64 a3, hk⟩
    · rw [hparse_ok] at hp
      cases hp
  rcases hparse with ⟨a4, ixLen, h7⟩
  have ⟨_, h9⟩ := require_run (by decide : Err.invalidInstructionData ≠ 0) h7
  have step_nonDup : ∀ {p : Ptr} {k : Unit → SolanaM Unit} {s : SvmState},
      SolanaM.runEntry (AccountView.requireNonDup p >>= k) s = (0, result) →
      SolanaM.runEntry (k ()) s = (0, result) := by
    intro p k s hnd
    unfold AccountView.requireNonDup at hnd
    simp only [Bind.bind] at hnd
    exact (require_run (by decide : Err.invalidAccountData ≠ 0) hnd).2
  have h10 := step_nonDup h9
  have h11 := step_nonDup h10
  have h12 : SolanaM.runEntry (do
      AccountView.requireSigner authority
      requireKeyEq (AccountView.ownerPtr (Input.firstAccount input)) (a4 + 8 + ixLen) Err.illegalOwner
      let size ← AccountView.dataLen (Input.firstAccount input)
      SolanaM.require (size == quotaSize) Err.invalidAccountData
      let operation ← loadU64 (a4 + 8) 0
      let first ← loadU64 (a4 + 8) 8
      let second ← loadU64 (a4 + 8) 16
      if operation == 1 then initializeQuota (Input.firstAccount input) authority first second
      else if operation == 2 then reserveQuota (Input.firstAccount input) authority first second
      else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold AccountView.requireWritable at h11
    simp only [Bind.bind] at h11
    exact (require_run (by decide : Err.invalidAccountData ≠ 0) h11).2
  have ⟨hsig, h13⟩ : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      SolanaM.runEntry (do
        requireKeyEq (AccountView.ownerPtr (Input.firstAccount input)) (a4 + 8 + ixLen) Err.illegalOwner
        let size ← AccountView.dataLen (Input.firstAccount input)
        SolanaM.require (size == quotaSize) Err.invalidAccountData
        let operation ← loadU64 (a4 + 8) 0
        let first ← loadU64 (a4 + 8) 8
        let second ← loadU64 (a4 + 8) 16
        if operation == 1 then initializeQuota (Input.firstAccount input) authority first second
        else if operation == 2 then reserveQuota (Input.firstAccount input) authority first second
        else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold AccountView.requireSigner at h12
    simp only [Bind.bind] at h12
    have ⟨hs, hk⟩ := require_run (by decide : Err.missingRequiredSignature ≠ 0) h12
    exact ⟨by simpa using hs, hk⟩
  refine ⟨hsig, ?_⟩
  have h14 : SolanaM.runEntry (do
      let size ← AccountView.dataLen (Input.firstAccount input)
      SolanaM.require (size == quotaSize) Err.invalidAccountData
      let operation ← loadU64 (a4 + 8) 0
      let first ← loadU64 (a4 + 8) 8
      let second ← loadU64 (a4 + 8) 16
      if operation == 1 then initializeQuota (Input.firstAccount input) authority first second
      else if operation == 2 then reserveQuota (Input.firstAccount input) authority first second
      else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold requireKeyEq at h13
    have hpk : pubkeyEq (AccountView.ownerPtr (Input.firstAccount input)) (a4 + 8 + ixLen) state =
        .ok (decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
          readPubkey state (a4 + 8 + ixLen))) state :=
      (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩
    rcases step_bind_run h13 with ⟨_, sa, hkq, hk⟩ | ⟨c, sa, hkq, hc0, _⟩
    · simp only [Bind.bind, SolanaM.bind, hpk, SolanaM.require] at hkq
      by_cases heq : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (a4 + 8 + ixLen)
      · simp [heq, SolanaM.pure] at hkq; obtain ⟨_, rfl⟩ := hkq; exact hk
      · simp [heq, SolanaM.fail] at hkq
    · exfalso
      simp only [Bind.bind, SolanaM.bind, hpk, SolanaM.require] at hkq
      by_cases heq : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (a4 + 8 + ixLen)
      · simp [heq, SolanaM.pure] at hkq
      · simp [heq, SolanaM.fail] at hkq
        exact absurd (hkq.1.trans hc0) (by decide : Err.illegalOwner ≠ 0)
  have h15 : SolanaM.runEntry (do
      let operation ← loadU64 (a4 + 8) 0
      let first ← loadU64 (a4 + 8) 8
      let second ← loadU64 (a4 + 8) 16
      if operation == 1 then initializeQuota (Input.firstAccount input) authority first second
      else if operation == 2 then reserveQuota (Input.firstAccount input) authority first second
      else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    unfold AccountView.dataLen at h14
    exact (require_run (by decide : Err.invalidAccountData ≠ 0) (rawLoadU64_run h14)).2
  unfold loadU64 at h15
  have h16 := rawLoadU64_run h15
  have h17 := rawLoadU64_run h16
  have h18 := rawLoadU64_run h17
  by_cases hop1 : (state.readU64 (a4 + 8 + 0) == 1) = true
  · simp only [hop1, ↓reduceIte] at h18
    exfalso
    have hne0 : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) ≠ 0 := by
      rw [initialized]; decide
    have hfail := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
      (state.readU64 (a4 + 8 + 8)) (state.readU64 (a4 + 8 + 16)) state hne0
    rw [h18] at hfail
    exact hfail.1 rfl
  · simp only [hop1, Bool.false_eq_true, ↓reduceIte] at h18
    by_cases hop2 : (state.readU64 (a4 + 8 + 0) == 2) = true
    · simp only [hop2, ↓reduceIte] at h18
      by_cases hneq : readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
          readPubkey state (AccountView.keyPtr authority)
      · exact hneq
      · exfalso
        unfold SolanaM.runEntry reserveQuota requireKeyEq AccountView.readDataU64 rawLoadU64 at h18
        have hpk : pubkeyEq (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
            (AccountView.keyPtr authority) state = .ok false state :=
          (pubkeyEq_ok_iff _ _ false state state).mpr ⟨by simp [hneq], rfl⟩
        have h19 := rawLoadU64_run h18
        have ⟨_, h20⟩ := require_run (by decide : Err.uninitializedAccount ≠ 0) h19
        rcases step_bind_run h20 with ⟨b, sb, hpe, _⟩ | ⟨c, sb, hpe, hc0, _⟩
        · simp only [Bind.bind, SolanaM.bind, hpk, SolanaM.require, SolanaM.fail,
            Bool.false_eq_true, ↓reduceIte] at hpe
          cases hpe
        · simp only [Bind.bind, SolanaM.bind, hpk, SolanaM.require, SolanaM.fail,
            Bool.false_eq_true, ↓reduceIte, SvmStep.err.injEq] at hpe
          exact absurd (hpe.1.trans hc0) (by decide : Err.incorrectProgramId ≠ 0)
    · simp only [hop2, Bool.false_eq_true, ↓reduceIte, SolanaM.runEntry, SolanaM.fail] at h18
      cases h18
