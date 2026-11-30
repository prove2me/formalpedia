-- Prove2me | Theorems.hex_5f.hex_7c.Thm_analyticOnNhd_integral_of_dominated_of_fderiv_le
-- name    : analyticOnNhd_integral_of_dominated_of_fderiv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:04.95317+00:00
-- url     : https://prove2.me/theorems/5f7c6472-240b-4026-90c5-eab2e31be544
-- title:
--   analytic On Nhd integral of dominated of fderiv le: analytic On Nhd integral of dominated of fderiv le
-- statement:
--   An integral on a finite-dimensional complex parameter space is analytic if, locally at every
--   parameter, its pointwise Fréchet derivatives have an integrable uniform bound. The hypotheses
--   are grouped pointwise so that the dominating function and neighborhood may depend on the base
--   parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L69-L85
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean#L69-L85

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory Set
open scoped Topology
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem analyticOnNhd_integral_of_dominated_of_fderiv_le
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {μ : Measure α} {U : Set P} {F : P → α → E}
    (hU : IsOpen U)
    (hdom : ∀ x ∈ U, ∃ (s : Set P) (bound : α → ℝ)
        (F' : P → α → P →L[ℂ] E),
      s ∈ nhds x ∧
      (∀ᶠ y in nhds x, AEStronglyMeasurable (F y) μ) ∧
      Integrable (F x) μ ∧ AEStronglyMeasurable (F' x) μ ∧
      (∀ᵐ a ∂μ, ∀ y ∈ s, ‖F' y a‖ ≤ bound a) ∧ Integrable bound μ ∧
      (∀ᵐ a ∂μ, ∀ y ∈ s, HasFDerivAt (F · a) (F' y a) y)) :
    AnalyticOnNhd ℂ (fun x ↦ ∫ a, F x a ∂μ) U := by sorry
