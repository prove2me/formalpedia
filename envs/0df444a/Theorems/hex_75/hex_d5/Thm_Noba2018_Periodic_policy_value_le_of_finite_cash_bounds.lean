-- Prove2me | Theorems.hex_75.hex_d5.Thm_Noba2018_Periodic_policy_value_le_of_finite_cash_bounds
-- name    : Noba2018.Periodic.policy_value_le_of_finite_cash_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:39.478475+00:00
-- url     : https://prove2.me/theorems/75d5351f-720f-5e91-ace4-d8c0c09d966b
-- title:
--   Finite-horizon cash bounds imply the periodic policy-value bound
-- statement:
--   Uniform upper bounds on expected discounted finite-horizon payments extend to total discounted payments by monotone convergence, retaining an observation coincident with the strict ruin infimum.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Monotone convergence of the discounted cash sums. The ruin tie stays in both
the finite-horizon and full-horizon expressions. No condition on the terminal
value at a large time is required for verification by a nonnegative test. -/

theorem Noba2018.Periodic.policy_value_le_of_finite_cash_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (C : ℝ≥0∞)
    (hT : ∀ n, Measurable (T n)) (ha : ∀ n, Measurable (a n))
    (hR : Measurable (ruin L x T a))
    (hbound : ∀ t : ℝ≥0,
      (∫⁻ ω, (∑' n, if T n ω ≤ t ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) ∂P) ≤ C) :
    policyValue L q x T a ≤ C := by sorry
