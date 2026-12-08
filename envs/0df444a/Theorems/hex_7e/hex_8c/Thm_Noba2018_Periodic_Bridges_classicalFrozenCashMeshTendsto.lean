-- Prove2me | Theorems.hex_7e.hex_8c.Thm_Noba2018_Periodic_Bridges_classicalFrozenCashMeshTendsto
-- name    : Noba2018.Periodic.Bridges.classicalFrozenCashMeshTendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:56:17.116094+00:00
-- url     : https://prove2.me/theorems/7e8c6203-c685-523d-976f-e084dca1b5e5
-- title:
--   classicalFrozenCashMeshTendsto
-- statement:
--   Pass from the finite stopped classical dividend mesh to the actual cash, terminal value and expected budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_ab.hex_84.Thm_Noba2018_Periodic_Bridges_classicalDiscountedCdfMeshSandwich
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The frozen cumulative mass is exactly the distribution function of the
classical dividends restricted to the true payable times and closed local horizon.
This distinguishes a strictly positive ruin endpoint from the initial atom. -/
private theorem classicalRestrictedDividendMass
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ t : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    ((dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))) (Icc 0 (t : ℝ)) =
      ENNReal.ofReal (classicalFrozenPaid X D x ω θ t) := by
  let τ := ruinTime X x D ω
  rw [Measure.restrict_apply measurableSet_Icc]
  have hclosed (u : ℝ≥0) (huθ : u ≤ θ) (hut : u ≤ t)
      (hu : u = 0 ∨ (u : ℝ≥0∞) < τ)
      (hcut : ∀ s : ℝ, s ≤ (t : ℝ) → s ≤ (θ : ℝ) → s ≤ (u : ℝ)) :
      Icc (0 : ℝ) (t : ℝ) ∩ (paymentTimes τ ∩ Iic (θ : ℝ)) =
        Icc (0 : ℝ) (u : ℝ) := by
    ext y
    constructor
    · rintro ⟨⟨hy0,hyt⟩,_,hyθ⟩
      exact ⟨hy0,hcut y hyt hyθ⟩
    · rintro ⟨hy0,hyu⟩
      refine ⟨⟨hy0, hyu.trans (by exact_mod_cast hut)⟩,
        ⟨hy0, ?_⟩,hyu.trans (by exact_mod_cast huθ)⟩
      rcases hu with hu | hu
      · subst u
        exact Or.inl (le_antisymm (by simpa using hyu) hy0)
      · have hy' : ENNReal.ofReal y ≤ (u : ℝ≥0∞) := by
          simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hyu
        exact Or.inr (hy'.trans_lt hu)
  change dividendMeasure D ω
    (Icc 0 (t : ℝ) ∩ (paymentTimes τ ∩ Iic (θ : ℝ))) =
      ENNReal.ofReal (classicalFrozenPaid X D x ω θ t)
  unfold classicalFrozenPaid
  by_cases ht : t < θ
  · rw [if_pos ht,
      hclosed t ht.le le_rfl (Or.inr ((ENNReal.coe_lt_coe.mpr ht).trans_le hθ))
        (fun _ hs _ => hs)]
    exact avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD ω t
  · rw [if_neg ht]
    have hθt : θ ≤ t := le_of_not_gt ht
    by_cases h : θ = 0 ∨ (θ : ℝ≥0∞) < τ
    · rw [if_pos h, hclosed θ le_rfl hθt h (fun _ _ hs => hs)]
      exact avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD ω θ
    · rw [if_neg h]
      have hp : (0 : ℝ≥0) < θ := pos_of_ne_zero (fun h0 => h (Or.inl h0))
      have hp' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hp
      have hτ : τ = (θ : ℝ≥0∞) :=
        le_antisymm (not_lt.mp (fun h' => h (Or.inr h'))) hθ
      have hEq : Icc (0 : ℝ) (t : ℝ) ∩ (paymentTimes τ ∩ Iic (θ : ℝ)) =
          Ico (0 : ℝ) (θ : ℝ) := by
        ext y
        constructor
        · rintro ⟨⟨hy0,_⟩,⟨_,hy⟩,_⟩
          refine ⟨hy0,?_⟩
          rcases hy with rfl | hy
          · exact hp'
          · rw [hτ] at hy
            exact (ENNReal.ofReal_lt_coe_iff hy0).1 hy
        · rintro ⟨hy0,hyθ⟩
          refine ⟨⟨hy0,hyθ.le.trans (by exact_mod_cast hθt)⟩, ⟨hy0,Or.inr ?_⟩,hyθ.le⟩
          rw [hτ]
          exact (ENNReal.ofReal_lt_coe_iff hy0).2 hyθ
      rw [hEq]
      exact dividendMeasure_Ico_zero_eq_dividendValue D hD ω θ



/-- Right-discounted frozen classical cash, including its initial atom,
converges pathwise to the exact discounted restricted Stieltjes cash.
A deterministic funded upper bound serves as a common cash envelope. -/

theorem Noba2018.Periodic.Bridges.classicalFrozenCashMeshTendsto (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x q R : ℝ) (hq : 0 ≤ q) (hD : IsAdmissible X x D) (ω : Ω)
    (θ : ℝ≥0) (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ t ≤ θ, x + X.X t ω ≤ R)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → ℕ) (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hu : ∀ m, Monotone (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hCover : ∀ m, θ ≤ u m (k m))
    (hW : ∀ m i, u m (i+1) ≤ u m i + Δ m) :
    let A := classicalFrozenPaid X D x ω θ
    let C := fun m => A 0 + ∑ i ∈ Finset.range (k m),
      Real.exp (-q*(u m (i+1) : ℝ)) * (A (u m (i+1)) - A (u m i))
    let cash := (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    (∀ m, ‖C m‖ ≤ R) ∧ Tendsto C atTop (𝓝 cash) := by sorry
