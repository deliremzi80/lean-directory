import AmmMath.TickMath

open AmmMath.TickMath in
private theorem mulShift_gap {ra rb gap c : Nat} (hc : c ≤ Q64) (h : rb + gap ≤ ra) :
    rb + mulShift gap c ≤ ra ∧ mulShift rb c + mulShift gap c ≤ mulShift ra c := by
  refine ⟨?_, ?_⟩
  · have hle : mulShift gap c ≤ gap :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 gap]; exact Nat.mul_le_mul_left gap hc)
    omega
  · unfold mulShift
    have hq : 0 < Q64 := by unfold Q64; decide
    have h1 : (rb * c) / Q64 + (gap * c) / Q64 ≤ (rb * c + gap * c) / Q64 :=
      Nat.div_add_div_le_add_div
    have h2 : (rb * c + gap * c) / Q64 ≤ (ra * c) / Q64 := by
      apply Nat.div_le_div_right
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right c h
    exact Nat.le_trans h1 h2

open AmmMath.TickMath in
private theorem applyBits_gap (a : Nat) :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.2 ≤ Q64) → ∀ (ra rb gap : Nat),
      rb + gap ≤ ra → applyBits a l rb + applyAll l gap ≤ applyBits a l ra
  | [], _, _, _, _, h => h
  | (i, c) :: rest, hl, ra, rb, gap, h => by
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll]
    apply applyBits_gap a rest hrest
    have ⟨h0, h1⟩ := mulShift_gap hc h
    split
    · exact h1
    · exact h0

open AmmMath.TickMath in
private theorem factors_le_Q64 : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

open AmmMath.TickMath in
private theorem applyBits_congr {a b : Nat} :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, a.testBit p.1 = b.testBit p.1) → ∀ (r : Nat),
      applyBits a l r = applyBits b l r
  | [], _, _ => rfl
  | (i, c) :: rest, hl, r => by
    have hi := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = b.testBit q.1 :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi]
    exact applyBits_congr rest hrest _

open AmmMath.TickMath in
private theorem applyBits_all_true (a : Nat) :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, a.testBit p.1 = true) → ∀ (r : Nat),
      applyBits a l r = applyAll l r
  | [], _, _ => rfl
  | (i, c) :: rest, hl, r => by
    have hi := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = true :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, applyAll, hi, ↓reduceIte]
    exact applyBits_all_true a rest hrest _

open AmmMath.TickMath in
private theorem applyBits_all_false (a : Nat) :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, a.testBit p.1 = false) → ∀ (r : Nat),
      applyBits a l r = r
  | [], _, _ => rfl
  | (i, c) :: rest, hl, r => by
    have hi := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = false :=
      fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, hi, Bool.false_eq_true, ↓reduceIte]
    exact applyBits_all_false a rest hrest _

open AmmMath.TickMath in
private theorem applyBits_split (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, applyBits]
    exact ih _

private theorem mod_pow_succ (a m : Nat) :
    a % 2 ^ (m + 1) = a % 2 ^ m + 2 ^ m * (a / 2 ^ m % 2) := by
  have hp : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have h1 : a = 2 ^ m * (a / 2 ^ m) + a % 2 ^ m := (Nat.div_add_mod a (2 ^ m)).symm
  have h2 : a / 2 ^ m = 2 * (a / 2 ^ m / 2) + (a / 2 ^ m % 2) := (Nat.div_add_mod (a / 2 ^ m) 2).symm
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ ..
  rw [hpow]
  have hlt : 2 ^ m * (a / 2 ^ m % 2) + a % 2 ^ m < 2 ^ m * 2 := by
    have hm1 : a % 2 ^ m < 2 ^ m := Nat.mod_lt a hp
    have hm2 : a / 2 ^ m % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hm3 : 2 ^ m * (a / 2 ^ m % 2) ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ hm2
    omega
  have h3 : a = 2 ^ m * (2 * (a / 2 ^ m / 2) + a / 2 ^ m % 2) + a % 2 ^ m := by
    rw [← h2, ← h1]
  have h4 : 2 ^ m * (2 * (a / 2 ^ m / 2) + a / 2 ^ m % 2) + a % 2 ^ m =
      (2 ^ m * 2) * (a / 2 ^ m / 2) + (2 ^ m * (a / 2 ^ m % 2) + a % 2 ^ m) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have h5 : (2 ^ m * (2 * (a / 2 ^ m / 2) + a / 2 ^ m % 2) + a % 2 ^ m) % (2 ^ m * 2) =
      a % 2 ^ m + 2 ^ m * (a / 2 ^ m % 2) := by
    rw [h4, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.add_comm]
  exact (congrArg (· % (2 ^ m * 2)) h3).trans h5

private theorem testBit_all_ones (a : Nat) :
    ∀ m, (∀ j, j < m → a.testBit j = true) → a % 2 ^ m = 2 ^ m - 1
  | 0, _ => by simp [Nat.mod_one]
  | m + 1, hlo => by
    have ihm := testBit_all_ones a m (fun j hj => hlo j (by omega))
    have hbm := hlo m (by omega)
    have hbit1 : a / 2 ^ m % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hbm
      simpa using hbm
    rw [mod_pow_succ, hbit1, ihm, Nat.pow_succ]
    have hp : 0 < 2 ^ m := Nat.pow_pos (by omega)
    omega

open AmmMath.TickMath in
private theorem ratioAtAbsTick_step_zero {a : Nat} (h0 : a.testBit 0 = false) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have h1 : (a + 1).testBit 0 = true := by
    simp [Nat.testBit, Nat.shiftRight_zero] at h0 ⊢
    omega
  have hbits : ∀ i : Nat, 1 ≤ i → (a + 1).testBit i = a.testBit i := by
    intro i hi
    rcases i with _ | i
    · omega
    · simp only [Nat.testBit_succ]
      have hdiv : (a + 1) / 2 = a / 2 := by
        simp [Nat.testBit, Nat.shiftRight_zero] at h0
        omega
      rw [hdiv]
  unfold ratioAtAbsTick
  rw [h0, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [applyBits_congr FACTORS (fun p hp => hbits p.1 (by
    simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (subst h; decide)))]
  have hgap : BIT0_FACTOR + (Q64 - BIT0_FACTOR) ≤ Q64 := by unfold BIT0_FACTOR Q64; omega
  have hres := applyBits_gap a FACTORS factors_le_Q64 Q64 BIT0_FACTOR (Q64 - BIT0_FACTOR) hgap
  have hmin : 0 < applyAll FACTORS (Q64 - BIT0_FACTOR) := by decide
  omega

open AmmMath.TickMath in
private theorem ratioAtAbsTick_step_k {a k : Nat} (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (hlow : ∀ j, j < k → a.testBit j = true) (hk0 : a.testBit k = false) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have ht0 : a.testBit 0 = true := hlow 0 hk1
  have h1_0 : (a + 1).testBit 0 = false := by
    simp [Nat.testBit, Nat.shiftRight_zero] at ht0 ⊢
    omega
  have hm0 := testBit_all_ones a k hlow
  have hdiv : a / 2 ^ k % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hk0
    simpa using hk0
  have hmod : a % 2 ^ (k + 1) = 2 ^ k - 1 := by
    rw [mod_pow_succ, hdiv, hm0]; simp
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hpow1_pos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
  have hmod1 : (a + 1) % 2 ^ (k + 1) = 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have h1lt : 1 < 2 ^ (k + 1) := by rw [hpow]; omega
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt h1lt]
    have hsum : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [hsum, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hdiv_hi : (a + 1) / 2 ^ (k + 1) = a / 2 ^ (k + 1) := by
    have h1 : a = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + (2 ^ k - 1) := by
      have := (Nat.div_add_mod a (2 ^ (k + 1))).symm; omega
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have hlt : 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
    have ha1 : a + 1 = 2 ^ (k + 1) * (a / 2 ^ (k + 1)) + 2 ^ k := by omega
    rw [ha1, Nat.mul_add_div hpow1_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hbits_hi : ∀ i, k < i → (a + 1).testBit i = a.testBit i := by
    intro i hi
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ (k + 1) * 2 ^ (i - (k + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_hi]
  have hbits_lo1 : ∀ j, 1 ≤ j → j < k → (a + 1).testBit j = false := by
    intro j hj1 hjk
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (k + 1) = 2 ^ j * 2 ^ (k + 1 - j) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hjp : 0 < 2 ^ j := Nat.pow_pos (by omega)
    let q := (a + 1) / 2 ^ (k + 1)
    have hdecomp : a + 1 = 2 ^ (k + 1) * q + 2 ^ k := by
      have hdm := (Nat.div_add_mod (a + 1) (2 ^ (k + 1))).symm
      change a + 1 = 2 ^ (k + 1) * q + (a + 1) % 2 ^ (k + 1) at hdm
      omega
    have hkpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdecomp2 : a + 1 = 2 ^ j * (2 ^ (k + 1 - j) * q + 2 ^ (k - j)) := by
      rw [hdecomp, hpow, hkpow, Nat.mul_add, Nat.mul_assoc]
    rw [hdecomp2, Nat.mul_div_cancel_left _ hjp]
    have heven1 : 2 ∣ 2 ^ (k + 1 - j) := by
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have heven2 : 2 ∣ 2 ^ (k - j) := by
      have : k - j = (k - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hdvd : 2 ∣ 2 ^ (k + 1 - j) * q + 2 ^ (k - j) :=
      Nat.dvd_add (Nat.dvd_mul_right_of_dvd heven1 _) heven2
    simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
  have hk1_true : (a + 1).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    let q := (a + 1) / 2 ^ (k + 1)
    have hdecomp : a + 1 = 2 ^ k * (2 * q + 1) := by
      have hdivm := (Nat.div_add_mod (a + 1) (2 ^ (k + 1))).symm
      change a + 1 = 2 ^ (k + 1) * q + (a + 1) % 2 ^ (k + 1) at hdivm
      rw [hmod1, hpow, Nat.mul_assoc] at hdivm
      rw [hdivm, Nat.mul_add, Nat.mul_one]
    rw [hdecomp, Nat.mul_div_cancel_left _ hpow_pos]
    have hodd : (2 * q + 1) % 2 = 1 := by omega
    simp [hodd]
  have htake_split : FACTORS.take k = FACTORS.take (k - 1) ++ [(k, (FACTORS.getD (k - 1) (0, 0)).2)] := by
    have : ∀ m ∈ List.range 19, 1 ≤ m →
        FACTORS.take m = FACTORS.take (m - 1) ++ [(m, (FACTORS.getD (m - 1) (0, 0)).2)] := by decide
    exact this k (List.mem_range.mpr (by omega)) hk1
  have htake_lo : ∀ p ∈ FACTORS.take (k - 1), 1 ≤ p.1 ∧ p.1 < k := by
    have : ∀ m ∈ List.range 19, ∀ p ∈ FACTORS.take (m - 1), 1 ≤ p.1 ∧ p.1 < m := by decide
    exact this k (List.mem_range.mpr (by omega))
  have hdrop_hi : ∀ p ∈ FACTORS.drop k, k < p.1 := by
    have : ∀ m ∈ List.range 19, ∀ p ∈ FACTORS.drop m, m < p.1 := by decide
    exact this k (List.mem_range.mpr (by omega))
  have hgap_all : ∀ m ∈ List.range 19, 1 ≤ m →
      let ra := applyAll (FACTORS.take (m - 1)) BIT0_FACTOR
      let rb := mulShift Q64 (FACTORS.getD (m - 1) (0, 0)).2
      rb < ra ∧ 0 < applyAll (FACTORS.drop m) (ra - rb) := by decide
  obtain ⟨hlt_r, hmin_gap⟩ := hgap_all k (List.mem_range.mpr (by omega)) hk1
  let ra := applyAll (FACTORS.take (k - 1)) BIT0_FACTOR
  let rb := mulShift Q64 (FACTORS.getD (k - 1) (0, 0)).2
  have ha_pre : applyBits a (FACTORS.take k) BIT0_FACTOR = ra := by
    rw [htake_split, applyBits_split]
    rw [applyBits_all_true a (FACTORS.take (k - 1)) (fun p hp => hlow p.1 (htake_lo p hp).2)]
    simp [applyBits, hk0, ra]
  have hb_pre : applyBits (a + 1) (FACTORS.take k) Q64 = rb := by
    rw [htake_split, applyBits_split]
    rw [applyBits_all_false (a + 1) (FACTORS.take (k - 1))
      (fun p hp => hbits_lo1 p.1 (htake_lo p hp).1 (htake_lo p hp).2)]
    simp [applyBits, hk1_true, rb]
  unfold ratioAtAbsTick
  rw [ht0, h1_0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← List.take_append_drop k FACTORS, applyBits_split, applyBits_split, ha_pre, hb_pre]
  rw [applyBits_congr (FACTORS.drop k) (fun p hp => hbits_hi p.1 (hdrop_hi p hp))]
  have hdrop_le : ∀ p ∈ FACTORS.drop k, p.2 ≤ Q64 :=
    fun p hp => factors_le_Q64 p (List.mem_of_mem_drop hp)
  have hres := applyBits_gap a (FACTORS.drop k) hdrop_le ra rb (ra - rb) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hmin_gap) hres

open AmmMath.TickMath in
private theorem ratioAtAbsTick_succ {a : Nat} (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  by_cases h0 : a.testBit 0 = false
  · exact ratioAtAbsTick_step_zero h0
  · have ht0 : a.testBit 0 = true := by cases h : a.testBit 0 <;> simp_all
    have go : ∀ d k, d = 19 - k → 1 ≤ k → k ≤ 19 → (∀ j, j < k → a.testBit j = true) →
        ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
      intro d
      induction d with
      | zero =>
        intro k hd hk1 hk19 hlow
        have hk : k = 19 := by omega
        subst hk
        exfalso
        have h19 := testBit_all_ones a 19 hlow
        have : a < 2 ^ 19 - 1 := by omega
        rw [Nat.mod_eq_of_lt (by omega)] at h19
        omega
      | succ d ih =>
        intro k hd hk1 hk19 hlow
        by_cases hbk : a.testBit k = false
        · exact ratioAtAbsTick_step_k hk1 (by omega) hlow hbk
        · have hbt : a.testBit k = true := by cases h : a.testBit k <;> simp_all
          refine ih (k + 1) (by omega) (by omega) (by omega) ?_
          intro j hj
          by_cases hjk : j < k
          · exact hlow j hjk
          · have : j = k := by omega
            subst this; exact hbt
    exact go 18 1 rfl (by omega) (by omega) (fun j hj => by
      have h0j : j = 0 := by omega
      rw [h0j]; exact ht0)

open AmmMath.TickMath in
private theorem ratioAtAbsTick_strictAnti {a b : Nat} (hlt : a < b) (hb : b ≤ 443636) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  have go : ∀ d, 1 ≤ d → a + d ≤ 443636 → ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
    intro d
    induction d with
    | zero => intro h1; omega
    | succ d ih =>
      intro _ hle
      by_cases hd : d = 0
      · subst hd; exact ratioAtAbsTick_succ (by omega)
      · have h1 : ratioAtAbsTick (a + d + 1) < ratioAtAbsTick (a + d) := ratioAtAbsTick_succ (by omega)
        have h2 : ratioAtAbsTick (a + d) < ratioAtAbsTick a := ih (by omega) (by omega)
        exact Nat.lt_trans h1 h2
  have heq : a + (b - a) = b := by omega
  rw [← heq]
  exact go (b - a) (by omega) (by omega)

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hw := sqrt_price_at_tick_well_defined t
  have hw' := sqrt_price_at_tick_well_defined t'
  by_cases ht' : t' ≤ 0
  · have ht : t ≤ 0 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hnat : t'.natAbs < t.natAbs := by omega
    have hle : t.natAbs ≤ 443636 := by unfold MIN_TICK at hlo; omega
    exact ratioAtAbsTick_strictAnti hnat hle
  · have ht'_pos : 0 < t' := by omega
    by_cases ht : t ≤ 0
    · have hle_t : sqrtPriceAtTick t ≤ Q64 := hw.2.2.2.1 ht
      have h1 : (1 : Nat) ≤ t'.natAbs := by omega
      have hle1 : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
        by_cases h1eq : t'.natAbs = 1
        · rw [h1eq]; exact Nat.le_refl _
        · have hlt1 : 1 < t'.natAbs := by omega
          have hle_max : t'.natAbs ≤ 443636 := by unfold MAX_TICK at hhi; omega
          have hanti := ratioAtAbsTick_strictAnti hlt1 hle_max
          have hr1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
          omega
      have hpos' : 0 < ratioAtAbsTick t'.natAbs := hw'.1
      have hgt_q64 : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        apply (Nat.lt_div_iff_mul_lt hpos').2
        have hmul : (Q64 + 1) * ratioAtAbsTick t'.natAbs ≤ (Q64 + 1) * BIT0_FACTOR :=
          Nat.mul_le_mul_left _ hle1
        have hbound : (Q64 + 1) * BIT0_FACTOR ≤ U128_MAX := by decide
        have hle := Nat.le_trans hmul hbound
        have hsucc : Q64 * ratioAtAbsTick t'.natAbs + (ratioAtAbsTick t'.natAbs - 1) < (Q64 + 1) * ratioAtAbsTick t'.natAbs := by
          rw [Nat.succ_mul]; omega
        omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht'_pos]
      exact Nat.lt_of_le_of_lt hle_t hgt_q64
    · have ht_pos : 0 < t := by omega
      have hnat : t.natAbs < t'.natAbs := by omega
      have hle_max : t'.natAbs ≤ 443636 := by unfold MAX_TICK at hhi; omega
      have hanti : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        ratioAtAbsTick_strictAnti hnat hle_max
      have hpos_t : 0 < ratioAtAbsTick t.natAbs := hw.1
      have hle_t : ratioAtAbsTick t.natAbs ≤ Q64 := hw.2.1
      have hpos_t' : 0 < ratioAtAbsTick t'.natAbs := hw'.1
      have hq_le : Q64 - 1 ≤ U128_MAX / ratioAtAbsTick t.natAbs := by
        have h := hw.2.2.2.2 ht_pos
        unfold sqrtPriceAtTick at h
        rw [ite_eq_left ht_pos] at h
        exact h
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht_pos, ite_eq_left ht'_pos]
      let a := ratioAtAbsTick t.natAbs
      let b := ratioAtAbsTick t'.natAbs
      have hq_bound : b ≤ Q64 - 1 := by
        change ratioAtAbsTick t'.natAbs ≤ Q64 - 1; omega
      have hle_b : b ≤ U128_MAX / a := Nat.le_trans hq_bound hq_le
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le hpos_t').2
      have hdiv_a : (U128_MAX / a) * a ≤ U128_MAX := Nat.div_mul_le_self U128_MAX a
      have h1 : (U128_MAX / a + 1) * b = (U128_MAX / a) * b + b := Nat.succ_mul _ _
      have h2 : (U128_MAX / a) * b ≤ (U128_MAX / a) * (a - 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (U128_MAX / a) * (a - 1) + (U128_MAX / a) = (U128_MAX / a) * a := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : U128_MAX / a ≤ (U128_MAX / a) * a := Nat.le_mul_of_pos_right _ hpos_t
        omega
      have h4 : (U128_MAX / a + 1) * b ≤ (U128_MAX / a) * a := by omega
      exact Nat.le_trans h4 hdiv_a
