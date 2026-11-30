-- Prove2me | Theorems.hex_b7.hex_c9.Thm_SeveralComplexVariables_coeff_holomorphicTaylorSeries
-- name    : SeveralComplexVariables.coeff_holomorphicTaylorSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:57.458541+00:00
-- url     : https://prove2.me/theorems/b7c9eefd-50d6-5171-8313-e6d030bac2b9
-- title:
--   Several Complex Variables: coeff holomorphic Taylor Series
-- statement:
--   Formal Taylor coefficients coincide with the integral Cauchy coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L37-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L37-L43

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.coeff_holomorphicTaylorSeries {f : (Fin d → ℂ) → ℂ} {c : Fin d → ℂ}
    {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (holomorphicTaylorSeries f c) = polydiscCauchyCoeffWithRadii f c R m := by sorry
