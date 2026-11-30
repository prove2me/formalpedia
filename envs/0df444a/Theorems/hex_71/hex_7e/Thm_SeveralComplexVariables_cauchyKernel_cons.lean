-- Prove2me | Theorems.hex_71.hex_7e.Thm_SeveralComplexVariables_cauchyKernel_cons
-- name    : SeveralComplexVariables.cauchyKernel_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:06.557668+00:00
-- url     : https://prove2.me/theorems/717e4413-fa0c-58bd-aaae-0540af47eb11
-- title:
--   Several Complex Variables: cauchy Kernel cons
-- statement:
--   Splitting off the first coordinate factors the finite-product Cauchy kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L52-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L52-L55

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.cauchyKernel_cons {n : ℕ} (x : ℂ) (y : Fin n → ℂ) (w : Fin (n + 1) → ℂ) :
    (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i)⁻¹) =
      (x - w 0)⁻¹ * ∏ i, (y i - w i.succ)⁻¹ := by sorry
