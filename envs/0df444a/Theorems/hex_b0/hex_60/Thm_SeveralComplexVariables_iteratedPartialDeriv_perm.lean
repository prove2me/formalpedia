-- Prove2me | Theorems.hex_b0.hex_60.Thm_SeveralComplexVariables_iteratedPartialDeriv_perm
-- name    : SeveralComplexVariables.iteratedPartialDeriv_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:31.203141+00:00
-- url     : https://prove2.me/theorems/b060e146-d8ad-4d42-af0a-52186849287c
-- title:
--   Several Complex Variables: iterated Partial Deriv perm
-- statement:
--   Iterated coordinate derivatives depend only on the multiplicity of each coordinate,
--   not on their order in the differentiation list.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L140-L153
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L140-L153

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

theorem SeveralComplexVariables.iteratedPartialDeriv_perm {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {is js : List ι} (h : is.Perm js) :
    EqOn (iteratedPartialDeriv is f) (iteratedPartialDeriv js f) U := by sorry
