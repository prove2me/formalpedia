-- Prove2me | Theorems.hex_af.hex_46.Thm_SeveralComplexVariables_iteratedPartialDeriv_congrOn
-- name    : SeveralComplexVariables.iteratedPartialDeriv_congrOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:56.618187+00:00
-- url     : https://prove2.me/theorems/af46d45a-f097-5122-8fe9-e34213e6f212
-- title:
--   Several Complex Variables: iterated Partial Deriv congr On
-- statement:
--   Iterated coordinate derivatives agree on an open set where the original functions agree.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L157-L166
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L157-L166

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]

theorem SeveralComplexVariables.iteratedPartialDeriv_congrOn {U : Set (ι → ℂ)} {f g : (ι → ℂ) → F}
    (hU : IsOpen U) (hfg : EqOn f g U) (is : List ι) :
    EqOn (iteratedPartialDeriv is f) (iteratedPartialDeriv is g) U := by sorry
