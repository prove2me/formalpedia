-- Prove2me | Theorems.hex_da.hex_ff.Thm_DiffContOnCl_iteratedDeriv_eq_circleIntegral_sub_zpow_mul
-- name    : DiffContOnCl.iteratedDeriv_eq_circleIntegral_sub_zpow_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:21.183733+00:00
-- url     : https://prove2.me/theorems/daffc035-47f8-52bf-9feb-56fefa61bd4c
-- title:
--   Diff Cont On Cl: iterated Deriv eq circle Integral sub zpow mul
-- statement:
--   Cauchy's formula for every derivative at any point inside the circle. The function
--   need only be holomorphic in the open disk and continuous on its closure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyDerivatives.lean#L77-L97
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyDerivatives.lean#L77-L97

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

theorem DiffContOnCl.iteratedDeriv_eq_circleIntegral_sub_zpow_mul
    {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (hR : 0 < R) (n : ℕ) {w : ℂ} (hw : w ∈ ball c R) :
    iteratedDeriv n f w = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, R), (s - w) ^ (-(n + 1 : ℤ)) * f s := by sorry
