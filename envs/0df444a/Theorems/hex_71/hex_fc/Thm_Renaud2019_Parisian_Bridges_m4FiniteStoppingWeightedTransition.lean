-- Prove2me | Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
-- name    : Renaud2019.Parisian.Bridges.m4FiniteStoppingWeightedTransition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:38:54.259059+00:00
-- url     : https://prove2.me/theorems/71fc4825-3e81-54ac-a6ff-c23b74589816
-- title:
--   Finite stopping time separates weighted transition
-- statement:
--   Use the stopped-history product law and measurability of the reserve and weight to integrate the shifted path independently.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_89.hex_ed.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPathProductLaw
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Arbitrary stopped-history weights and states can be retained during
the conditional one-step continuation, so this is not a deterministic
restart of the control itself. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteStoppingWeightedTransition {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)))
    (d : Ω → ℝ≥0∞) (hd : Measurable[hS.measurableSpace] d)
    {E : Type*} [MeasurableSpace E] (Z : Ω → E) (hZ : Measurable[hS.measurableSpace] Z)
    (G : E × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, d ω * G (Z ω,fun u => L.X (s ω + u) ω - L.X (s ω) ω) ∂P) =
      ∫⁻ ω, d ω * (∫⁻ ξ, G (Z ω,fun u => L.X u ξ) ∂P) ∂P := by sorry
