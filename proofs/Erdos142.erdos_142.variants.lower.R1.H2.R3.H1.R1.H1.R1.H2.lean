import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H2
-- Credit: @Carson1903

namespace OMA.Varnavides

open Finset

lemma natCast_ne_zero_of_pos_lt {p d : ℕ} (hp : p.Prime) (hd0 : 0 < d) (hdp : d < p) :
    (d : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h
  have hle : p ≤ d := Nat.le_of_dvd hd0 hdvd
  omega

end OMA.Varnavides

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro k M p hp _inst hk hM hMp α A hα hA hthresh
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let Q : Finset (ZMod p) := Finset.univ.filter (fun q : ZMod p ↦ q ≠ 0)
  let Pairs : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ Q
  let S : ZMod p × ZMod p → Finset ℕ := fun w ↦
    (Finset.Icc 1 M).filter (fun i ↦ w.1 + (i : ZMod p) * w.2 ∈ A)
  let Dense : Finset (ZMod p × ZMod p) := Pairs.filter (fun w ↦ (α / 2) * (M : ℝ) < ((S w).card : ℝ))
  let APs : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u : ZMod p × ZMod p ↦
    u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hQ_card : Q.card = p - 1 := by
    have h1 : Q = Finset.univ.erase (0 : ZMod p) := by
      ext q; simp [Q]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hPairs_card : Pairs.card = p * (p - 1) := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, hQ_card]
  have hdouble : ∑ w ∈ Pairs, (S w).card = M * (p - 1) * A.card := by
    have h1 : ∑ w ∈ Pairs, (S w).card =
        ∑ w ∈ Pairs, ∑ i ∈ Finset.Icc 1 M, if w.1 + (i : ZMod p) * w.2 ∈ A then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.Icc 1 M,
        ∑ w ∈ Pairs, (if w.1 + (i : ZMod p) * w.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
      intro i _
      rw [Finset.sum_product]
      rw [Finset.sum_comm]
      have hq : ∀ q ∈ Q,
          ∑ b : ZMod p, (if b + (i : ZMod p) * q ∈ A then 1 else 0) = A.card := by
        intro q _
        have hcomp := Equiv.sum_comp (Equiv.addRight ((i : ZMod p) * q))
          (fun x : ZMod p ↦ if x ∈ A then (1 : ℕ) else 0)
        exact hcomp.trans (by simp [Finset.sum_boole])
      rw [Finset.sum_congr rfl hq, Finset.sum_const, hQ_card, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : M + 1 - 1 = M := by omega
    rw [this, mul_assoc]
  have hDense_lb : (α / 2) * (p : ℝ) * ((p : ℝ) - 1) ≤ (Dense.card : ℝ) := by
    have hsum_split : (∑ w ∈ Pairs, ((S w).card : ℝ)) =
        (∑ w ∈ Dense, ((S w).card : ℝ)) +
        ∑ w ∈ Pairs.filter (fun w ↦ ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ) := by
      exact (Finset.sum_filter_add_sum_filter_not Pairs _ _).symm
    have h1 : ∑ w ∈ Dense, ((S w).card : ℝ) ≤ (Dense.card : ℝ) * (M : ℝ) := by
      calc ∑ w ∈ Dense, ((S w).card : ℝ)
          ≤ ∑ _w ∈ Dense, (M : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            have hle : (S w).card ≤ (Finset.Icc 1 M).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at hle
            have : (S w).card ≤ M := by omega
            exact_mod_cast this
        _ = (Dense.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ w ∈ Pairs.filter (fun w ↦ ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ) ≤
        (Pairs.card : ℝ) * ((α / 2) * (M : ℝ)) := by
      calc ∑ w ∈ Pairs.filter (fun w ↦ ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((S w).card : ℝ)
          ≤ ∑ _w ∈ Pairs.filter (fun w ↦ ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ)), ((α / 2) * (M : ℝ)) := by
            apply Finset.sum_le_sum
            intro w hw
            exact le_of_not_gt (Finset.mem_filter.mp hw).2
        _ = ((Pairs.filter (fun w ↦ ¬ (α / 2) * (M : ℝ) < ((S w).card : ℝ))).card : ℝ) *
              ((α / 2) * (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Pairs.card : ℝ) * ((α / 2) * (M : ℝ)) := by
            gcongr
            exact Finset.filter_subset _ _
    have hp1 : 1 ≤ p := hp.one_le
    have hPairsR : (Pairs.card : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [hPairs_card, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    have hdoubleR : (∑ w ∈ Pairs, ((S w).card : ℝ)) = (M : ℝ) * ((p : ℝ) - 1) * (A.card : ℝ) := by
      rw [← Nat.cast_sum, hdouble, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      linarith
    have hlb : (M : ℝ) * ((p : ℝ) - 1) * (α * (p : ℝ)) ≤ ∑ w ∈ Pairs, ((S w).card : ℝ) := by
      rw [hdoubleR]
      exact mul_le_mul_of_nonneg_left hA (mul_nonneg hMpos.le hp1_nn)
    have hineq : (M : ℝ) * ((α / 2) * (p : ℝ) * ((p : ℝ) - 1)) ≤ (M : ℝ) * (Dense.card : ℝ) := by
      rw [hPairsR] at h2
      linarith
    exact le_of_mul_le_mul_left hineq hMpos
  have hDense_ub : Dense.card ≤ M ^ 2 * APs.card := by
    let Box := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
    let f : (ZMod p × ZMod p) × (ℕ × ℕ) → ZMod p × ZMod p := fun z ↦
      let q := (z.2.2 : ZMod p)⁻¹ * z.1.2
      (z.1.1 - (z.2.1 : ZMod p) * q, q)
    have hcov : Dense ⊆ (APs ×ˢ Box).image f := by
      intro w hw
      obtain ⟨hwP, hwD⟩ := Finset.mem_filter.mp hw
      have hqne : w.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hwP).2).2
      obtain ⟨a, d, hd0, hAP⟩ := hthresh (S w) (Finset.filter_subset _ _) hwD
      have ha_mem : a ∈ Finset.Icc 1 M := by
        simpa using (Finset.mem_filter.mp (hAP 0 (by omega))).1
      have h1_mem : a + d ∈ Finset.Icc 1 M := by
        simpa using (Finset.mem_filter.mp (hAP 1 (by omega))).1
      have hd_mem : d ∈ Finset.Icc 1 M := by
        have h0 := Finset.mem_Icc.mp ha_mem
        have h1 := Finset.mem_Icc.mp h1_mem
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hd_lt : d < p := lt_of_le_of_lt (Finset.mem_Icc.mp hd_mem).2 hMp
      have hdZ : (d : ZMod p) ≠ 0 := OMA.Varnavides.natCast_ne_zero_of_pos_lt hp hd0 hd_lt
      let u : ZMod p × ZMod p := (w.1 + (a : ZMod p) * w.2, (d : ZMod p) * w.2)
      have hu_mem : u ∈ APs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hdZ hqne, ?_⟩
        intro i
        have hi := (Finset.mem_filter.mp (hAP i.val i.isLt)).2
        have heq : u.1 + (i.val : ZMod p) * u.2 = w.1 + ((a + i.val * d : ℕ) : ZMod p) * w.2 := by
          dsimp [u]
          push_cast
          ring
        rwa [heq]
      refine Finset.mem_image.mpr ⟨(u, (a, d)),
        Finset.mem_product.mpr ⟨hu_mem, Finset.mem_product.mpr ⟨ha_mem, hd_mem⟩⟩, ?_⟩
      dsimp [f, u]
      have hq_rec : (d : ZMod p)⁻¹ * ((d : ZMod p) * w.2) = w.2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hdZ, one_mul]
      rw [hq_rec]
      apply Prod.ext
      · ring
      · rfl
    calc Dense.card
        ≤ ((APs ×ˢ Box).image f).card := Finset.card_le_card hcov
      _ ≤ (APs ×ˢ Box).card := Finset.card_image_le
      _ = APs.card * Box.card := Finset.card_product _ _
      _ = APs.card * (M * M) := by
          simp [Box, Finset.card_product, Nat.card_Icc]
      _ = M ^ 2 * APs.card := by ring
  have hDense_ubR : (Dense.card : ℝ) ≤ (M : ℝ) ^ 2 * (APs.card : ℝ) := by
    exact_mod_cast hDense_ub
  exact hDense_lb.trans hDense_ubR
