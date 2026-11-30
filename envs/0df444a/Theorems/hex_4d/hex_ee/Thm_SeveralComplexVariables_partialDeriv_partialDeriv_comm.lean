-- Prove2me | Theorems.hex_4d.hex_ee.Thm_SeveralComplexVariables_partialDeriv_partialDeriv_comm
-- name    : SeveralComplexVariables.partialDeriv_partialDeriv_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:53.074053+00:00
-- url     : https://prove2.me/theorems/4dee1f5c-e6a8-5d33-a2ee-ddf27d3de801
-- title:
--   Several Complex Variables: partial Deriv partial Deriv comm
-- statement:
--   Mixed coordinate derivatives commute for a holomorphic function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L121-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L121-L128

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

theorem SeveralComplexVariables.partialDeriv_partialDeriv_comm {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {z : ι → ℂ} (hz : z ∈ U) (i j : ι) :
    partialDeriv i (partialDeriv j f) z = partialDeriv j (partialDeriv i f) z := by sorry
