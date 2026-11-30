-- Prove2me | Theorems.hex_99.hex_a3.Thm_SeveralComplexVariables_analyticOnNhd_iff_differentiableAt_real_cauchyRiemann
-- name    : SeveralComplexVariables.analyticOnNhd_iff_differentiableAt_real_cauchyRiemann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:19:39.870905+00:00
-- url     : https://prove2.me/theorems/99a31820-291a-530b-9c51-5f3f82b98a0c
-- title:
--   Several Complex Variables: analytic On Nhd iff differentiable At real cauchy Riemann
-- statement:
--   On an open set, holomorphy is equivalent to real differentiability together with the
--   coordinate Cauchy–Riemann equations. Continuous real differentiability is not needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L61-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L61-L88

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem SeveralComplexVariables.analyticOnNhd_iff_differentiableAt_real_cauchyRiemann
    {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → F} :
    AnalyticOnNhd ℂ f U ↔
      (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
        ∀ z ∈ U, ∀ i, fderiv ℝ f z (Pi.single i I) = I • fderiv ℝ f z (Pi.single i 1) := by sorry
