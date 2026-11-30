-- Prove2me | Theorems.hex_66.hex_79.Thm_hasDerivAt_circleIntegral_sub_zpow_mul
-- name    : hasDerivAt_circleIntegral_sub_zpow_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:16.683819+00:00
-- url     : https://prove2.me/theorems/6679d47b-f13a-5f9e-aaaa-6522b71bea69
-- title:
--   has Deriv At circle Integral sub zpow mul: has Deriv At circle Integral sub zpow mul
-- statement:
--   Differentiation in the evaluation point raises the order of the circle Cauchy kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyDerivatives.lean#L34-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyDerivatives.lean#L34-L73

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Metric Filter Set
open scoped Topology
public section
noncomputable section

theorem hasDerivAt_circleIntegral_sub_zpow_mul
    {c w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : w ∈ ball c R)
    {f : ℂ → ℂ} (hf : ContinuousOn f (sphere c R)) (n : ℕ) :
    HasDerivAt (fun w => ∮ s in C(c, R), (s - w) ^ (-(n + 1 : ℤ)) * f s)
      (((n : ℂ) + 1) * ∮ s in C(c, R), (s - w) ^ (-((n + 1 : ℕ) + 1 : ℤ)) * f s) w := by sorry
