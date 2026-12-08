import OMAReductions.R_OeisA11545_conjecture2_R2

/-!
# Worley-Dujella fixed-constant Diophantine approximation bound

Direct proof of `OMA.R_OeisA11545_conjecture2_R2.H1` (for constant `11 / 10` and `3 ≤ r.den`)
from the recursive definition of `Real.convergent`.
-/

-- Step OeisA11545.conjecture2.R2.H1: hypothesis H1 of reduction OeisA11545.conjecture2.R2
-- Credit: @Carson1903

namespace OMA_Worley_11545

private lemma fract_pos_of_irrational {x : ℝ} (hx : Irrational x) : 0 < Int.fract x := by
  refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
  intro h0
  have hfl : x = (⌊x⌋ : ℝ) := by
    have : x - (⌊x⌋ : ℝ) = 0 := h0.symm
    linarith
  exact hx ⟨(⌊x⌋ : ℚ), by simpa using hfl.symm⟩

private lemma irrational_fract_inv {x : ℝ} (hx : Irrational x) :
    Irrational (Int.fract x)⁻¹ := by
  intro ⟨q, hq⟩
  have hfr_ne : Int.fract x ≠ 0 := (fract_pos_of_irrational hx).ne'
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hq
    exact inv_ne_zero hfr_ne hq.symm
  have hfr_eq : Int.fract x = (q : ℝ)⁻¹ := by
    rw [hq, inv_inv]
  refine hx ⟨(⌊x⌋ : ℚ) + q⁻¹, ?_⟩
  push_cast
  have hsum : (⌊x⌋ : ℝ) + Int.fract x = x := by
    unfold Int.fract
    ring
  linarith only [hfr_eq, hsum]

private lemma one_lt_fract_inv {x : ℝ} (hx : Irrational x) :
    1 < (Int.fract x)⁻¹ :=
  (one_lt_inv₀ (fract_pos_of_irrational hx)).mpr (Int.fract_lt_one x)

private lemma convergent_pos_of_one_lt :
    ∀ (n : ℕ) (x : ℝ), Irrational x → 1 < x → 0 < x.convergent n
  | 0, x, _, hx => by
    rw [Real.convergent_zero]
    have h1 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx.le)
    exact_mod_cast lt_of_lt_of_le Int.zero_lt_one h1
  | n + 1, x, hx, hx1 => by
    rw [Real.convergent_succ]
    have h1 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx1.le)
    have hfl : (0 : ℚ) < (⌊x⌋ : ℚ) := by
      exact_mod_cast lt_of_lt_of_le Int.zero_lt_one h1
    have hrec : 0 < (Int.fract x)⁻¹.convergent n :=
      convergent_pos_of_one_lt n (Int.fract x)⁻¹ (irrational_fract_inv hx) (one_lt_fract_inv hx)
    exact add_pos hfl (inv_pos.mpr hrec)

private lemma add_inv_rat_num_den (k : ℤ) {q : ℚ} (hq : 0 < q) :
    (k + q⁻¹).num = k * q.num + (q.den : ℤ) ∧
      ((k + q⁻¹).den : ℤ) = q.num := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_ne : q.num.natAbs ≠ 0 := by omega
  have hcop : Nat.Coprime (k * q.num + (q.den : ℤ)).natAbs q.num.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (k * q.num + (q.den : ℤ)).natAbs q.num.natAbs ∣
        (k * q.num + (q.den : ℤ)).natAbs := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (k * q.num + (q.den : ℤ)).natAbs q.num.natAbs ∣
        q.num.natAbs := Nat.gcd_dvd_right _ _
    set d := Nat.gcd (k * q.num + (q.den : ℤ)).natAbs q.num.natAbs
    have hd1z : (d : ℤ) ∣ k * q.num + (q.den : ℤ) := Int.natCast_dvd.mpr hd1
    have hd2z : (d : ℤ) ∣ q.num := Int.natCast_dvd.mpr hd2
    have hd3z : (d : ℤ) ∣ (q.den : ℤ) := by
      have := dvd_sub hd1z (dvd_mul_of_dvd_right hd2z k)
      simpa using this
    have hd3 : d ∣ q.den := Int.natCast_dvd_natCast.mp hd3z
    have hdg : d ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd2 hd3
    rw [q.reduced] at hdg
    exact Nat.dvd_one.mp hdg
  let w : ℚ := ⟨k * q.num + (q.den : ℤ), q.num.natAbs, hden_ne, hcop⟩
  have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hnatq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hnat]
  have hnum_ne : (q.num : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
  have hden_qne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have heq : (k : ℚ) + q⁻¹ = w := by
    rw [← w.num_div_den, ← q.num_div_den]
    change (k : ℚ) + ((q.num : ℚ) / (q.den : ℚ))⁻¹ =
      ((k * q.num + (q.den : ℤ) : ℤ) : ℚ) / (q.num.natAbs : ℚ)
    rw [hnatq, inv_div]
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have := congrArg Rat.num heq
    simpa [w] using this
  · have := congrArg (fun r : ℚ => (r.den : ℤ)) heq
    simpa [w, hnat] using this

private lemma convergent_succ_num_den {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (x.convergent (n + 1)).num =
      ⌊x⌋ * ((Int.fract x)⁻¹.convergent n).num + (((Int.fract x)⁻¹.convergent n).den : ℤ) ∧
    ((x.convergent (n + 1)).den : ℤ) = ((Int.fract x)⁻¹.convergent n).num := by
  rw [Real.convergent_succ]
  exact add_inv_rat_num_den ⌊x⌋
    (convergent_pos_of_one_lt n (Int.fract x)⁻¹ (irrational_fract_inv hx) (one_lt_fract_inv hx))

private lemma convergent_zero_num_den (x : ℝ) :
    (x.convergent 0).num = ⌊x⌋ ∧ ((x.convergent 0).den : ℤ) = 1 := by
  simp [Real.convergent_zero]

private lemma convergent_det :
    ∀ (n : ℕ) (x : ℝ), Irrational x →
      (x.convergent (n + 1)).num * ((x.convergent n).den : ℤ) -
        (x.convergent n).num * ((x.convergent (n + 1)).den : ℤ) = (-1 : ℤ) ^ n
  | 0, x, hx => by
    obtain ⟨hp1, hq1⟩ := convergent_succ_num_den hx 0
    obtain ⟨hp0, hq0⟩ := convergent_zero_num_den x
    obtain ⟨_, hq0'⟩ := convergent_zero_num_den (Int.fract x)⁻¹
    rw [hp1, hq1, hp0, hq0, hq0']
    ring
  | n + 1, x, hx => by
    obtain ⟨hp2, hq2⟩ := convergent_succ_num_den hx (n + 1)
    obtain ⟨hp1, hq1⟩ := convergent_succ_num_den hx n
    have ih := convergent_det n (Int.fract x)⁻¹ (irrational_fract_inv hx)
    rw [hp2, hq2, hp1, hq1]
    calc
      (⌊x⌋ * ((Int.fract x)⁻¹.convergent (n + 1)).num +
          (((Int.fract x)⁻¹.convergent (n + 1)).den : ℤ)) *
          ((Int.fract x)⁻¹.convergent n).num -
        (⌊x⌋ * ((Int.fract x)⁻¹.convergent n).num +
          (((Int.fract x)⁻¹.convergent n).den : ℤ)) *
          ((Int.fract x)⁻¹.convergent (n + 1)).num
        = -(((Int.fract x)⁻¹.convergent (n + 1)).num *
            (((Int.fract x)⁻¹.convergent n).den : ℤ) -
            ((Int.fract x)⁻¹.convergent n).num *
            (((Int.fract x)⁻¹.convergent (n + 1)).den : ℤ)) := by ring
      _ = -((-1 : ℤ) ^ n) := by rw [ih]
      _ = (-1 : ℤ) ^ (n + 1) := by ring

private lemma convergent_sign :
    ∀ (n : ℕ) (x : ℝ), Irrational x →
      0 < (-1 : ℝ) ^ n * (((x.convergent n).den : ℝ) * x - ((x.convergent n).num : ℝ))
  | 0, x, hx => by
    obtain ⟨hp0, hq0⟩ := convergent_zero_num_den x
    have hq0r : ((x.convergent 0).den : ℝ) = 1 := by exact_mod_cast hq0
    have hp0r : ((x.convergent 0).num : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast hp0
    rw [pow_zero, one_mul, hq0r, one_mul, hp0r]
    exact fract_pos_of_irrational hx
  | n + 1, x, hx => by
    obtain ⟨hp1, hq1⟩ := convergent_succ_num_den hx n
    set y : ℝ := (Int.fract x)⁻¹
    set f : ℝ := (⌊x⌋ : ℝ)
    set A : ℝ := ((y.convergent n).num : ℝ)
    set B : ℝ := ((y.convergent n).den : ℝ)
    have hq1r : ((x.convergent (n + 1)).den : ℝ) = A := by
      change ((x.convergent (n + 1)).den : ℝ) = ((y.convergent n).num : ℝ)
      rw [← Int.cast_natCast, hq1]
    have hp1r : ((x.convergent (n + 1)).num : ℝ) = f * A + B := by
      change ((x.convergent (n + 1)).num : ℝ) =
        (⌊x⌋ : ℝ) * ((y.convergent n).num : ℝ) + ((y.convergent n).den : ℝ)
      rw [hp1]
      push_cast
      rfl
    have hinv_pos : 0 < y := lt_trans zero_lt_one (one_lt_fract_inv hx)
    have hfr_eq : x = f + y⁻¹ := by
      dsimp [f, y]
      rw [inv_inv]
      unfold Int.fract
      ring
    have ih : 0 < (-1 : ℝ) ^ n * (B * y - A) :=
      convergent_sign n y (irrational_fract_inv hx)
    have hcalc :
        (-1 : ℝ) ^ (n + 1) * (((x.convergent (n + 1)).den : ℝ) * x -
          ((x.convergent (n + 1)).num : ℝ)) =
        ((-1 : ℝ) ^ n * (B * y - A)) / y := by
      rw [hq1r, hp1r, hfr_eq]
      field_simp [hinv_pos.ne']
      ring
    rw [hcalc]
    exact div_pos ih hinv_pos

private lemma convergent_recurrence :
    ∀ (n : ℕ) (x : ℝ), Irrational x →
      ∃ c : ℕ, 1 ≤ c ∧
        (x.convergent (n + 2)).num =
          (c : ℤ) * (x.convergent (n + 1)).num + (x.convergent n).num ∧
        ((x.convergent (n + 2)).den : ℤ) =
          (c : ℤ) * ((x.convergent (n + 1)).den : ℤ) + ((x.convergent n).den : ℤ)
  | 0, x, hx => by
    let x1 := (Int.fract x)⁻¹
    have hx1 : Irrational x1 := irrational_fract_inv hx
    let x2 := (Int.fract x1)⁻¹
    have hx2_gt : 1 < x2 := one_lt_fract_inv hx1
    have hc_ge : (1 : ℤ) ≤ ⌊x2⌋ := Int.le_floor.mpr (by exact_mod_cast hx2_gt.le)
    refine ⟨⌊x2⌋.natAbs, by omega, ?_, ?_⟩
    · have hcn : (⌊x2⌋.natAbs : ℤ) = ⌊x2⌋ := Int.natAbs_of_nonneg (by omega)
      obtain ⟨hp0, _⟩ := convergent_zero_num_den x
      obtain ⟨hp1, _⟩ := convergent_succ_num_den hx 0
      obtain ⟨hp2, _⟩ := convergent_succ_num_den hx 1
      obtain ⟨hp10, hq10⟩ := convergent_zero_num_den x1
      obtain ⟨hp11, hq11⟩ := convergent_succ_num_den hx1 0
      obtain ⟨hp20, hq20⟩ := convergent_zero_num_den x2
      rw [hp2, hp1, hp0, hp11, hq11, hp10, hq10, hp20, hq20, hcn]
      ring
    · have hcn : (⌊x2⌋.natAbs : ℤ) = ⌊x2⌋ := Int.natAbs_of_nonneg (by omega)
      obtain ⟨_, hq0⟩ := convergent_zero_num_den x
      obtain ⟨_, hq1⟩ := convergent_succ_num_den hx 0
      obtain ⟨_, hq2⟩ := convergent_succ_num_den hx 1
      obtain ⟨hp10, _⟩ := convergent_zero_num_den x1
      obtain ⟨hp11, _⟩ := convergent_succ_num_den hx1 0
      obtain ⟨hp20, hq20⟩ := convergent_zero_num_den x2
      rw [hq2, hq1, hq0, hp11, hp10, hp20, hq20, hcn]
      ring
  | n + 1, x, hx => by
    obtain ⟨c, hc, hnum, hden⟩ :=
      convergent_recurrence n (Int.fract x)⁻¹ (irrational_fract_inv hx)
    obtain ⟨hp3, hq3⟩ := convergent_succ_num_den hx (n + 2)
    obtain ⟨hp2, hq2⟩ := convergent_succ_num_den hx (n + 1)
    obtain ⟨hp1, hq1⟩ := convergent_succ_num_den hx n
    refine ⟨c, hc, ?_, ?_⟩
    · rw [hp3, hp2, hp1, hnum, hden]
      ring
    · rw [hq3, hq2, hq1, hnum]

private lemma convergent_den_mono {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (x.convergent n).den ≤ (x.convergent (n + 1)).den := by
  cases n with
  | zero =>
    have hq0 : (x.convergent 0).den = 1 := by exact_mod_cast (convergent_zero_num_den x).2
    rw [hq0]
    exact (x.convergent 1).pos
  | succ k =>
    obtain ⟨c, hc, _, hden⟩ := convergent_recurrence k x hx
    have hqk : (0 : ℤ) < ((x.convergent k).den : ℤ) := by exact_mod_cast (x.convergent k).pos
    have hqk1 : (0 : ℤ) < ((x.convergent (k + 1)).den : ℤ) := by
      exact_mod_cast (x.convergent (k + 1)).pos
    have hcz : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    have : ((x.convergent (k + 1)).den : ℤ) ≤ ((x.convergent (k + 2)).den : ℤ) := by
      nlinarith only [hden, hqk, hqk1, hcz]
    exact_mod_cast this

private lemma convergent_den_ge_id {x : ℝ} (hx : Irrational x) :
    ∀ n : ℕ, n ≤ (x.convergent n).den
  | 0 => Nat.zero_le _
  | 1 => (x.convergent 1).pos
  | n + 2 => by
    obtain ⟨c, hc, _, hden⟩ := convergent_recurrence n x hx
    have ih := convergent_den_ge_id hx (n + 1)
    have hqn : (1 : ℤ) ≤ ((x.convergent n).den : ℤ) := by exact_mod_cast (x.convergent n).pos
    have hqn1 : (1 : ℤ) ≤ ((x.convergent (n + 1)).den : ℤ) := by
      exact_mod_cast (x.convergent (n + 1)).pos
    have hihz : ((n + 1 : ℕ) : ℤ) ≤ ((x.convergent (n + 1)).den : ℤ) := by exact_mod_cast ih
    have hcz : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    have : ((n + 2 : ℕ) : ℤ) ≤ ((x.convergent (n + 2)).den : ℤ) := by
      push_cast at hihz ⊢
      nlinarith only [hden, hqn, hqn1, hihz, hcz]
    exact_mod_cast this

private lemma exists_convergent_bracket {x : ℝ} (hx : Irrational x) {q : ℕ} (hq : 1 ≤ q) :
    ∃ m : ℕ, (x.convergent m).den ≤ q ∧ q < (x.convergent (m + 1)).den := by
  classical
  have hex : ∃ n : ℕ, q < (x.convergent n).den :=
    ⟨q + 1, lt_of_lt_of_le (Nat.lt_succ_self q) (convergent_den_ge_id hx (q + 1))⟩
  have hn : q < (x.convergent (Nat.find hex)).den := Nat.find_spec hex
  have hn_ne : Nat.find hex ≠ 0 := by
    intro h0
    have hq0 : (x.convergent 0).den = 1 := by
      exact_mod_cast (convergent_zero_num_den x).2
    rw [h0, hq0] at hn
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  refine ⟨m, ?_, by simpa [hm] using hn⟩
  have hnot : ¬ (q < (x.convergent m).den) :=
    Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
  omega

end OMA_Worley_11545

theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R2.H1 := by
  intro x r hx _ hrden happrox
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq3 : 3 ≤ q := hrden
  obtain ⟨m, hqm_le, hq_lt⟩ := OMA_Worley_11545.exists_convergent_bracket hx (by omega : 1 ≤ q)
  set pm : ℤ := (x.convergent m).num
  set qm : ℕ := (x.convergent m).den
  set pm1 : ℤ := (x.convergent (m + 1)).num
  set qm1 : ℕ := (x.convergent (m + 1)).den
  have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have hqm_lez : (qm : ℤ) ≤ (q : ℤ) := by exact_mod_cast hqm_le
  have hq_ltz : (q : ℤ) < (qm1 : ℤ) := by exact_mod_cast hq_lt
  have hqm_posz : (0 : ℤ) < (qm : ℤ) := by exact_mod_cast (x.convergent m).pos
  have hqm1_posz : (0 : ℤ) < (qm1 : ℤ) := by exact_mod_cast (x.convergent (m + 1)).pos
  have hdet : pm1 * (qm : ℤ) - pm * (qm1 : ℤ) = (-1 : ℤ) ^ m :=
    OMA_Worley_11545.convergent_det m x hx
  set s : ℤ := (-1 : ℤ) ^ m * (p * (qm : ℤ) - (q : ℤ) * pm)
  set t : ℤ := (-1 : ℤ) ^ m * ((q : ℤ) * pm1 - p * (qm1 : ℤ))
  have hsign2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hp_eq : p = s * pm1 + t * pm := by
    have hcalc : s * pm1 + t * pm =
        ((-1 : ℤ) ^ m) * (pm1 * (qm : ℤ) - pm * (qm1 : ℤ)) * p := by
      dsimp [s, t]
      ring
    rw [hcalc, hdet]
    have : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = ((-1 : ℤ) ^ m) ^ 2 := by ring
    rw [this, hsign2, one_mul]
  have hq_eq : (q : ℤ) = s * (qm1 : ℤ) + t * (qm : ℤ) := by
    have hcalc : s * (qm1 : ℤ) + t * (qm : ℤ) =
        ((-1 : ℤ) ^ m) * (pm1 * (qm : ℤ) - pm * (qm1 : ℤ)) * (q : ℤ) := by
      dsimp [s, t]
      ring
    rw [hcalc, hdet]
    have : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = ((-1 : ℤ) ^ m) ^ 2 := by ring
    rw [this, hsign2, one_mul]
  set em : ℝ := (-1 : ℝ) ^ m * ((qm : ℝ) * x - (pm : ℝ))
  set em1 : ℝ := (-1 : ℝ) ^ (m + 1) * ((qm1 : ℝ) * x - (pm1 : ℝ))
  have hem_pos : 0 < em := OMA_Worley_11545.convergent_sign m x hx
  have hem1_pos : 0 < em1 := OMA_Worley_11545.convergent_sign (m + 1) x hx
  have hnorm_id : (qm1 : ℝ) * em + (qm : ℝ) * em1 = 1 := by
    have hdetr : (pm1 : ℝ) * (qm : ℝ) - (pm : ℝ) * (qm1 : ℝ) = (-1 : ℝ) ^ m := by
      exact_mod_cast hdet
    have hsign2r : ((-1 : ℝ) ^ m) ^ 2 = 1 := by exact_mod_cast hsign2
    have hlin : (qm1 : ℝ) * em + (qm : ℝ) * em1 =
        (-1 : ℝ) ^ m * ((pm1 : ℝ) * (qm : ℝ) - (pm : ℝ) * (qm1 : ℝ)) := by
      dsimp [em, em1]
      ring
    rw [hlin, hdetr]
    nlinarith only [hsign2r]
  have hqx_sub_p : (-1 : ℝ) ^ m * ((q : ℝ) * x - (p : ℝ)) =
      -(s : ℝ) * em1 + (t : ℝ) * em := by
    have hpr : (p : ℝ) = (s : ℝ) * (pm1 : ℝ) + (t : ℝ) * (pm : ℝ) := by exact_mod_cast hp_eq
    have hqr : (q : ℝ) = (s : ℝ) * (qm1 : ℝ) + (t : ℝ) * (qm : ℝ) := by exact_mod_cast hq_eq
    rw [hpr, hqr]
    dsimp [em, em1]
    ring
  have hq_abs_lt : (q : ℝ) * |(-1 : ℝ) ^ m * ((q : ℝ) * x - (p : ℝ))| < 11 / 10 := by
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hrat_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      have := r.num_div_den
      have hcast : ((r : ℚ) : ℝ) = ((r.num : ℚ) / (r.den : ℚ) : ℝ) := by
        exact_mod_cast this.symm
      simpa [p, q] using hcast
    have hdiff : |x - (r : ℝ)| = |(q : ℝ) * x - (p : ℝ)| / (q : ℝ) := by
      rw [hrat_eq, show x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) by
        field_simp [hq_pos_r.ne'], abs_div, abs_of_pos hq_pos_r]
    have hmul : (q : ℝ) * |(q : ℝ) * x - (p : ℝ)| = (q : ℝ) ^ 2 * |x - (r : ℝ)| := by
      rw [hdiff]
      field_simp [hq_pos_r.ne']
    have habs_sign : |(-1 : ℝ) ^ m * ((q : ℝ) * x - (p : ℝ))| = |(q : ℝ) * x - (p : ℝ)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs_sign, hmul]
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hlt := (lt_div_iff₀ hq2_pos).mp happrox
    linarith only [hlt]
  rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
  · -- Case s < 0
    set v : ℤ := -s
    have hv_ge1 : 1 ≤ v := by omega
    have hq_vt : (q : ℤ) = t * (qm : ℤ) - v * (qm1 : ℤ) := by
      dsimp [v]; linarith only [hq_eq]
    have ht_ge2 : 2 ≤ t := by
      nlinarith only [hq_vt, hv_ge1, hq_ltz, hqm_lez, hqm_posz, hqm1_posz]
    have hpos_val : 0 < (v : ℝ) * em1 + (t : ℝ) * em := by
      have hvr : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge1
      have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
      nlinarith only [hvr, htr, hem_pos, hem1_pos]
    have habs_val : |(-1 : ℝ) ^ m * ((q : ℝ) * x - (p : ℝ))| =
        (v : ℝ) * em1 + (t : ℝ) * em := by
      rw [hqx_sub_p]
      have hvr : (v : ℝ) = -(s : ℝ) := by exact_mod_cast (show v = -s from rfl)
      have hlin : -(s : ℝ) * em1 + (t : ℝ) * em = (v : ℝ) * em1 + (t : ℝ) * em := by
        rw [hvr]
      rw [hlin, abs_of_pos hpos_val]
    rw [habs_val] at hq_abs_lt
    have hdich : 10 * (q : ℤ) * t < 11 * (qm1 : ℤ) ∨ 10 * (q : ℤ) * v < 11 * (qm : ℤ) := by
      by_contra hnot
      push Not at hnot
      have h1r : (11 : ℝ) * (qm1 : ℝ) ≤ 10 * (q : ℝ) * (t : ℝ) := by exact_mod_cast hnot.1
      have h2r : (11 : ℝ) * (qm : ℝ) ≤ 10 * (q : ℝ) * (v : ℝ) := by exact_mod_cast hnot.2
      nlinarith only [h1r, h2r, hnorm_id, hq_abs_lt, hem_pos, hem1_pos]
    have hv_eq1 : v = 1 := by
      by_contra hne
      have hv2 : 2 ≤ v := by omega
      have hqt_gt : v * (qm1 : ℤ) < (q : ℤ) * t := by
        nlinarith only [hq_vt, hqm_lez, ht_ge2, hq3z]
      rcases hdich with h1 | h2
      · nlinarith only [h1, hqt_gt, hv2, hqm1_posz]
      · nlinarith only [h2, hqm_lez, hv2, hqm_posz]
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      have hqm_eq1 : (qm : ℤ) = 1 := by
        dsimp [qm]
        rw [hm0]
        exact (OMA_Worley_11545.convergent_zero_num_den x).2
      rcases hdich with h1 | h2
      · rw [hv_eq1, hqm_eq1] at hq_vt
        nlinarith only [h1, hq_vt, hq3z, hqm1_posz]
      · nlinarith only [h2, hv_eq1, hqm_eq1, hq3z]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    obtain ⟨c, hc, hrec_p, hrec_q⟩ := OMA_Worley_11545.convergent_recurrence k x hx
    set pk : ℤ := (x.convergent k).num
    set qk : ℕ := (x.convergent k).den
    have hqk_posz : (0 : ℤ) < (qk : ℤ) := by exact_mod_cast (x.convergent k).pos
    have hqk_lez : (qk : ℤ) ≤ (qm : ℤ) := by
      exact_mod_cast OMA_Worley_11545.convergent_den_mono hx k
    have hp_rew : p = (t - (c : ℤ)) * pm + (-1 : ℤ) * pk := by
      have hs_eq : s = -1 := by omega
      rw [hs_eq] at hp_eq
      change pm1 = (c : ℤ) * pm + pk at hrec_p
      linarith only [hp_eq, hrec_p]
    have hq_rew : (q : ℤ) = (t - (c : ℤ)) * (qm : ℤ) + (-1 : ℤ) * (qk : ℤ) := by
      change (qm1 : ℤ) = (c : ℤ) * (qm : ℤ) + (qk : ℤ) at hrec_q
      rw [hv_eq1] at hq_vt
      linarith only [hq_vt, hrec_q]
    have htc_ge2 : 2 ≤ t - (c : ℤ) := by
      nlinarith only [hq_rew, hqm_lez, hqk_posz, hqm_posz]
    have htc_eq2 : t - (c : ℤ) = 2 := by
      by_contra hne
      have htc3 : 3 ≤ t - (c : ℤ) := by omega
      have hq_ge2 : 2 * (qm : ℤ) ≤ (q : ℤ) := by
        nlinarith only [hq_rew, htc3, hqk_lez, hqm_posz]
      rcases hdich with h1 | h2
      · nlinarith only [h1, hq_ge2, hq_vt, hv_eq1, ht_ge2, hq3z, hqm1_posz]
      · nlinarith only [h2, hq_ge2, hv_eq1, hqm_posz]
    refine ⟨k, 2, -1, by decide, ?_, ?_⟩
    · rw [htc_eq2] at hp_rew; exact hp_rew
    · rw [htc_eq2] at hq_rew; exact hq_rew
  · -- Case s = 0
    have hq_tm : (q : ℤ) = t * (qm : ℤ) := by rw [hs_zero] at hq_eq; simpa using hq_eq
    have hp_tm : p = t * pm := by rw [hs_zero] at hp_eq; simpa using hp_eq
    have ht_pos : 0 < t := by nlinarith only [hq_tm, hq3z, hqm_posz]
    have ht_dvd_p : t.natAbs ∣ p.natAbs := by
      have : (t.natAbs : ℤ) ∣ p := ⟨pm, by rw [hp_tm, Int.natAbs_of_nonneg ht_pos.le]⟩
      exact Int.natCast_dvd.mp this
    have ht_dvd_q : t.natAbs ∣ q := by
      have : (t.natAbs : ℤ) ∣ (q : ℤ) := ⟨qm, by rw [hq_tm, Int.natAbs_of_nonneg ht_pos.le]⟩
      exact Int.natCast_dvd_natCast.mp this
    have ht_abs1 : t.natAbs = 1 := by
      have hdg := Nat.dvd_gcd ht_dvd_p ht_dvd_q
      rw [r.reduced] at hdg
      exact Nat.dvd_one.mp hdg
    have ht1 : t = 1 := by omega
    have hqm_eq : (qm : ℤ) = (q : ℤ) := by rw [ht1, one_mul] at hq_tm; exact hq_tm.symm
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      have hq0 : (qm : ℤ) = 1 := by
        dsimp [qm]; rw [hm0]; exact (OMA_Worley_11545.convergent_zero_num_den x).2
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
    refine ⟨k, 1, 0, by decide, ?_, ?_⟩
    · rw [ht1, one_mul] at hp_tm
      rw [Nat.cast_one, one_mul, zero_mul, add_zero]
      exact hp_tm
    · rw [ht1, one_mul] at hq_tm
      rw [Nat.cast_one, one_mul, zero_mul, add_zero]
      exact hq_tm
  · -- Case s > 0
    have hs_ge1 : 1 ≤ s := by omega
    have ht_neg : t < 0 := by
      nlinarith only [hq_eq, hs_ge1, hq_ltz, hqm_posz, hqm1_posz]
    set u : ℤ := -t
    have hu_ge1 : 1 ≤ u := by omega
    have hq_su : (q : ℤ) = s * (qm1 : ℤ) - u * (qm : ℤ) := by
      dsimp [u]; linarith only [hq_eq]
    have hpos_val : 0 < (s : ℝ) * em1 + (u : ℝ) * em := by
      have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
      have hur : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
      nlinarith only [hsr, hur, hem_pos, hem1_pos]
    have habs_val : |(-1 : ℝ) ^ m * ((q : ℝ) * x - (p : ℝ))| =
        (s : ℝ) * em1 + (u : ℝ) * em := by
      rw [hqx_sub_p]
      have hur : (u : ℝ) = -(t : ℝ) := by exact_mod_cast (show u = -t from rfl)
      have hlin : -(s : ℝ) * em1 + (t : ℝ) * em = -((s : ℝ) * em1 + (u : ℝ) * em) := by
        rw [hur]; ring
      rw [hlin, abs_neg, abs_of_pos hpos_val]
    rw [habs_val] at hq_abs_lt
    have hdich : 10 * (q : ℤ) * u < 11 * (qm1 : ℤ) ∨ 10 * (q : ℤ) * s < 11 * (qm : ℤ) := by
      by_contra hnot
      push Not at hnot
      have h1r : (11 : ℝ) * (qm1 : ℝ) ≤ 10 * (q : ℝ) * (u : ℝ) := by exact_mod_cast hnot.1
      have h2r : (11 : ℝ) * (qm : ℝ) ≤ 10 * (q : ℝ) * (s : ℝ) := by exact_mod_cast hnot.2
      nlinarith only [h1r, h2r, hnorm_id, hq_abs_lt, hem_pos, hem1_pos]
    by_cases hs1 : s = 1
    · by_cases hu2 : u ≤ 2
      · have hneg_u : -u = t := by omega
        refine ⟨m, 1, -u, ?_, ?_, ?_⟩
        · have : (-u).natAbs ≤ 2 := by omega
          simpa using this
        · rw [Nat.cast_one, hneg_u]; rw [hs1] at hp_eq; exact hp_eq
        · rw [Nat.cast_one, hneg_u]; rw [hs1] at hq_eq; exact hq_eq
      · have hu3 : 3 ≤ u := by omega
        by_cases hm0 : m = 0
        · have hqm_eq1 : (qm : ℤ) = 1 := by
            dsimp [qm]; rw [hm0]; exact (OMA_Worley_11545.convergent_zero_num_den x).2
          rcases hdich with h1 | h2
          · nlinarith only [h1, hq_su, hs1, hqm_eq1, hu3, hq3z]
          · nlinarith only [h2, hs1, hqm_eq1, hq3z]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          obtain ⟨c, hc, hrec_p, hrec_q⟩ := OMA_Worley_11545.convergent_recurrence k x hx
          set pk : ℤ := (x.convergent k).num
          set qk : ℕ := (x.convergent k).den
          have hqk_posz : (0 : ℤ) < (qk : ℤ) := by exact_mod_cast (x.convergent k).pos
          have hqk_lez : (qk : ℤ) ≤ (qm : ℤ) := by
            exact_mod_cast OMA_Worley_11545.convergent_den_mono hx k
          have hp_rew : p = ((c : ℤ) - u) * pm + pk := by
            rw [hs1] at hp_eq
            change pm1 = (c : ℤ) * pm + pk at hrec_p
            dsimp [u] at *; linarith only [hp_eq, hrec_p]
          have hq_rew : (q : ℤ) = ((c : ℤ) - u) * (qm : ℤ) + (qk : ℤ) := by
            change (qm1 : ℤ) = (c : ℤ) * (qm : ℤ) + (qk : ℤ) at hrec_q
            rw [hs1] at hq_su
            linarith only [hq_su, hrec_q]
          have hcu_ge0 : 0 ≤ (c : ℤ) - u := by
            nlinarith only [hq_rew, hqm_lez, hqk_lez, hq3z, hqm_posz]
          have hcu_le1 : (c : ℤ) - u ≤ 1 := by
            by_contra hnot
            have hcu2 : 2 ≤ (c : ℤ) - u := by omega
            have hq_ge2 : 2 * (qm : ℤ) ≤ (q : ℤ) := by
              nlinarith only [hq_rew, hcu2, hqk_posz, hqm_posz]
            rcases hdich with h1 | h2
            · nlinarith only [h1, hq_su, hs1, hq_ge2, hu3, hqm_posz]
            · nlinarith only [h2, hs1, hq_ge2, hqm_posz]
          by_cases hcu0 : (c : ℤ) - u = 0
          · refine ⟨k, 0, 1, by decide, ?_, ?_⟩
            · rw [hcu0] at hp_rew; simpa [p, pm, pk] using hp_rew
            · rw [hcu0] at hq_rew; simpa [q, qm, qk] using hq_rew
          · have hcu1 : (c : ℤ) - u = 1 := by omega
            refine ⟨k, 1, 1, by decide, ?_, ?_⟩
            · rw [hcu1] at hp_rew; simpa [p, pm, pk] using hp_rew
            · rw [hcu1] at hq_rew; simpa [q, qm, qk] using hq_rew
    · have hs2 : 2 ≤ s := by omega
      have h1 : 10 * (q : ℤ) * u < 11 * (qm1 : ℤ) := by
        rcases hdich with h1 | h2
        · exact h1
        · nlinarith only [h2, hs2, hqm_lez, hqm_posz]
      have hs_eq2 : s = 2 := by
        by_contra hne
        have hs3 : 3 ≤ s := by omega
        have hlt2 : 2 * (qm1 : ℤ) < u * (qm : ℤ) := by
          nlinarith only [hq_su, hq_ltz, hs3, hqm1_posz]
        nlinarith only [h1, hlt2, hqm_lez, hu_ge1, hqm1_posz]
      have hu_eq1 : u = 1 := by
        by_contra hne
        have hu2 : 2 ≤ u := by omega
        nlinarith only [h1, hq_su, hs_eq2, hu2, hqm_lez, hq3z]
      have ht_eq : t = -1 := by omega
      refine ⟨m, 2, -1, by decide, ?_, ?_⟩
      · rw [hs_eq2, ht_eq] at hp_eq; simpa [p, pm, pm1] using hp_eq
      · rw [hs_eq2, ht_eq] at hq_eq; simpa [q, qm, qm1] using hq_eq
