import LeanGuard

open LeanGuard in
private theorem decLE_lt : ∀ (bs : Bytes), decLE bs < 256 ^ bs.length
  | [] => by simp [decLE]
  | b :: bs => by
    simp only [decLE, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.toNat_lt
    have ih := decLE_lt bs
    have hpos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    omega

open LeanGuard in
private theorem encLE_decLE : ∀ (bs : Bytes), encLE bs.length (decLE bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, encLE, decLE]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [hmod, hdiv, UInt8.ofNat_toNat, encLE_decLE bs]

open LeanGuard in
private theorem takeN_spec {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.length_take_of_le ‹_›, (List.take_append_drop w bs).symm⟩
  · contradiction

open LeanGuard in
private theorem readLE_spec {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) :
    n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some kr =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨k, rest⟩ := kr
    obtain ⟨rfl, rfl⟩ := h
    have ⟨hlen, hbs⟩ := takeN_spec ht
    refine ⟨?_, ?_⟩
    · rw [← hlen]; exact decLE_lt k
    · rw [hbs, ← hlen, encLE_decLE k]

open LeanGuard in
private theorem done_spec {α : Type} {a b : α} {r : Bytes} (h : done a r = some b) :
    a = b ∧ r = [] := by
  unfold done at h
  split at h
  · simp only [Option.some.injEq] at h
    exact ⟨h, ‹_›⟩
  · contradiction

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    change decodeSystem d = some op at h
    revert h; fun_cases decodeSystem d <;> intro h
    · rename_i r1
      dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 8 r1 with
      | none => simp [hr] at h
      | some nr =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨hn, henc⟩ := readLE_spec hr
        exact ⟨rfl, hn, by simp [encodeOp, hr0, henc]⟩
    · simp at h
  | ata =>
    change decodeAta d = some op at h
    revert h; fun_cases decodeAta d <;> intro h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, trivial, rfl⟩
    · simp at h
  | memo =>
    change some (.memo d) = some op at h
    simp only [Option.some.injEq] at h; subst h
    exact ⟨rfl, trivial, rfl⟩
  | computeBudget =>
    change decodeComputeBudget d = some op at h
    revert h; fun_cases decodeComputeBudget d <;> intro h
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 4 r1 with
      | none => simp [hr] at h
      | some ur =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨hu, henc⟩ := readLE_spec hr
        exact ⟨rfl, hu, by simp [encodeOp, hr0, henc]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 8 r1 with
      | none => simp [hr] at h
      | some pr =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨hp, henc⟩ := readLE_spec hr
        exact ⟨rfl, hp, by simp [encodeOp, hr0, henc]⟩
    · simp at h
  | token =>
    change decodeToken d = some op at h
    revert h; fun_cases decodeToken d <;> intro h
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 8 r1 with
      | none => simp [hr] at h
      | some ar =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        exact ⟨rfl, ha, by simp [encodeOp, hr0, henc]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr1 : readLE 8 r1 with
      | none => simp [hr1] at h
      | some ar =>
        simp only [hr1] at h
        cases hr2 : readLE 1 ar.2 with
        | none => simp [hr2] at h
        | some dr =>
          simp only [hr2] at h
          obtain ⟨rfl, hr0⟩ := done_spec h
          obtain ⟨ha, henc1⟩ := readLE_spec hr1
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          exact ⟨rfl, ⟨ha, hd⟩, by simp [encodeOp, hr0, henc1, henc2]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 8 r1 with
      | none => simp [hr] at h
      | some ar =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        exact ⟨rfl, ha, by simp [encodeOp, hr0, henc]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr1 : readLE 8 r1 with
      | none => simp [hr1] at h
      | some ar =>
        simp only [hr1] at h
        cases hr2 : readLE 1 ar.2 with
        | none => simp [hr2] at h
        | some dr =>
          simp only [hr2] at h
          obtain ⟨rfl, hr0⟩ := done_spec h
          obtain ⟨ha, henc1⟩ := readLE_spec hr1
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          exact ⟨rfl, ⟨ha, hd⟩, by simp [encodeOp, hr0, henc1, henc2]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr1 : readLE 1 r1 with
      | none => simp [hr1] at h
      | some tr =>
        simp only [hr1] at h
        cases hk : decodeOptKey tr.2 with
        | none => simp [hk] at h
        | some kr =>
          simp only [hk] at h
          obtain ⟨rfl, hr0⟩ := done_spec h
          obtain ⟨ht, henc1⟩ := readLE_spec hr1
          generalize htr2 : tr.2 = s at hk henc1
          revert hk henc1; fun_cases decodeOptKey s <;> intro hk henc1
          · simp only [Option.some.injEq] at hk
            subst hk
            dsimp only at hr0
            exact ⟨rfl, ⟨ht, fun _ hc => by cases hc⟩, by simp [encodeOp, hr0, henc1]⟩
          · rename_i r2
            cases htk : takeN 32 r2 with
            | none => simp [htk] at hk
            | some kk =>
              simp only [htk, Option.map_some, Option.some.injEq] at hk
              subst hk
              dsimp only at hr0
              obtain ⟨hklen, hkk⟩ := takeN_spec htk
              exact ⟨rfl, ⟨ht, fun key hkey => by cases hkey; exact hklen⟩, by simp [encodeOp, hr0, henc1, hkk]⟩
          · simp at hk
    · obtain ⟨rfl, hr0⟩ := done_spec h
      exact ⟨rfl, trivial, by simp [encodeOp, hr0]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr : readLE 8 r1 with
      | none => simp [hr] at h
      | some ar =>
        simp only [hr] at h
        obtain ⟨rfl, hr0⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        exact ⟨rfl, ha, by simp [encodeOp, hr0, henc]⟩
    · rename_i r1; dsimp only [Bind.bind, Option.bind] at h
      cases hr1 : readLE 8 r1 with
      | none => simp [hr1] at h
      | some ar =>
        simp only [hr1] at h
        cases hr2 : readLE 1 ar.2 with
        | none => simp [hr2] at h
        | some dr =>
          simp only [hr2] at h
          obtain ⟨rfl, hr0⟩ := done_spec h
          obtain ⟨ha, henc1⟩ := readLE_spec hr1
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          exact ⟨rfl, ⟨ha, hd⟩, by simp [encodeOp, hr0, henc1, henc2]⟩
    · simp at h
  | escrow =>
    change (decodeEsc d).map .esc = some op at h
    cases hesc : decodeEsc d with
    | none => simp [hesc] at h
    | some e =>
      simp only [hesc, Option.map_some, Option.some.injEq] at h; subst h
      revert hesc; fun_cases decodeEsc d <;> intro hesc
      · rename_i r1; dsimp only [Bind.bind, Option.bind] at hesc
        cases ht : takeN 284 r1 with
        | none => simp [ht] at hesc
        | some ar =>
          simp only [ht] at hesc
          obtain ⟨rfl, hr0⟩ := done_spec hesc
          obtain ⟨hlen, har⟩ := takeN_spec ht
          exact ⟨rfl, hlen, by simp [encodeOp, hr0, har]⟩
      · rename_i r1; dsimp only [Bind.bind, Option.bind] at hesc
        cases ht : takeN 32 r1 with
        | none => simp [ht] at hesc
        | some hr =>
          simp only [ht] at hesc
          obtain ⟨rfl, hr0⟩ := done_spec hesc
          obtain ⟨hlen, hhr⟩ := takeN_spec ht
          exact ⟨rfl, hlen, by simp [encodeOp, hr0, hhr]⟩
      · rename_i r1; dsimp only [Bind.bind, Option.bind] at hesc
        cases ht1 : takeN 32 r1 with
        | none => simp [ht1] at hesc
        | some p1 =>
          simp only [ht1] at hesc
          cases ht2 : takeN 32 p1.2 with
          | none => simp [ht2] at hesc
          | some p2 =>
            simp only [ht2] at hesc
            cases ht3 : takeN 32 p2.2 with
            | none => simp [ht3] at hesc
            | some p3 =>
              simp only [ht3] at hesc
              cases hln : readLE 4 p3.2 with
              | none => simp [hln] at hesc
              | some p4 =>
                simp only [hln] at hesc
                cases hpr : takeN p4.1 p4.2 with
                | none => simp [hpr] at hesc
                | some p5 =>
                  simp only [hpr] at hesc
                  cases hpv : takeN 105 p5.2 with
                  | none => simp [hpv] at hesc
                  | some p6 =>
                    simp only [hpv] at hesc
                    obtain ⟨rfl, hr0⟩ := done_spec hesc
                    obtain ⟨hl1, hp1⟩ := takeN_spec ht1
                    obtain ⟨hl2, hp2⟩ := takeN_spec ht2
                    obtain ⟨hl3, hp3⟩ := takeN_spec ht3
                    obtain ⟨hn, hp4⟩ := readLE_spec hln
                    obtain ⟨hl5, hp5⟩ := takeN_spec hpr
                    obtain ⟨hl6, hp6⟩ := takeN_spec hpv
                    refine ⟨rfl, ⟨hl1, hl2, hl3, ?_, hl6⟩, ?_⟩
                    · rw [hl5]; exact hn
                    · simp only [encodeOp, hr0, hl5, hp1, hp2, hp3, hp4, hp5, hp6, List.append_nil]
      · simp only [Option.some.injEq] at hesc; subst hesc
        exact ⟨rfl, trivial, rfl⟩
      · simp only [Option.some.injEq] at hesc; subst hesc
        exact ⟨rfl, trivial, rfl⟩
      · rename_i r1; dsimp only [Bind.bind, Option.bind] at hesc
        cases ht : takeN 32 r1 with
        | none => simp [ht] at hesc
        | some kr =>
          simp only [ht] at hesc
          obtain ⟨rfl, hr0⟩ := done_spec hesc
          obtain ⟨hlen, hkr⟩ := takeN_spec ht
          exact ⟨rfl, hlen, by simp [encodeOp, hr0, hkr]⟩
      · simp at hesc
