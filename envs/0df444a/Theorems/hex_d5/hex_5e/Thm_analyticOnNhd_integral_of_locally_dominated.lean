-- Prove2me | Theorems.hex_d5.hex_5e.Thm_analyticOnNhd_integral_of_locally_dominated
-- name    : analyticOnNhd_integral_of_locally_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:16.137133+00:00
-- url     : https://prove2.me/theorems/d55e261f-cef0-5546-8056-24f798a1e78d
-- title:
--   analytic On Nhd integral of locally dominated: analytic On Nhd integral of locally dominated
-- statement:
--   A locally dominated holomorphic integrand has a holomorphic integral. The derivative
--   measurability assumption is often obtained from continuity on the integration domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/DominatedIntegral.lean#L23-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/DominatedIntegral.lean#L23-L71

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

theorem analyticOnNhd_integral_of_locally_dominated
    {μ : Measure α} {U : Set (ι → ℂ)} {F : (ι → ℂ) → α → ℂ}
    (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hderivmeas : ∀ x ∈ U,
      AEStronglyMeasurable (fun a => fderiv ℂ (F · a) x) μ)
    (hhol : ∀ᵐ a ∂μ, AnalyticOnNhd ℂ (F · a) U)
    (hdom : ∀ x ∈ U, ∃ (s : Set (ι → ℂ)) (bound : α → ℝ),
      s ∈ nhds x ∧ Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ s, ‖F y a‖ ≤ bound a) :
    AnalyticOnNhd ℂ (fun x => ∫ a, F x a ∂μ) U := by sorry
