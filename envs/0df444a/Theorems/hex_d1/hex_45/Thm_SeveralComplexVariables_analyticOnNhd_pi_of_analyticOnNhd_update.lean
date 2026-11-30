-- Prove2me | Theorems.hex_d1.hex_45.Thm_SeveralComplexVariables_analyticOnNhd_pi_of_analyticOnNhd_update
-- name    : SeveralComplexVariables.analyticOnNhd_pi_of_analyticOnNhd_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:55.940079+00:00
-- url     : https://prove2.me/theorems/d145378d-e3f1-4ccc-af52-cb8fb187bc1b
-- title:
--   Several Complex Variables: analytic On Nhd pi of analytic On Nhd update
-- statement:
--   **Osgood's theorem, finite-product form.** A jointly continuous function on an open subset of
--   a finite product of copies of `ℂ` is jointly analytic when all of its one-coordinate restrictions
--   are analytic.
--
--   This is weaker than Hartogs' theorem, which drops the continuity hypothesis. Continuity is
--   present in every current application in this library.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Osgood.lean#L55-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Osgood.lean#L55-L100

module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.analyticOnNhd_pi_of_analyticOnNhd_update
    {ι : Type*} [Fintype ι] {U : Set (ι → ℂ)} {f : (ι → ℂ) → E}
    (hU : IsOpen U) (hfc : ContinuousOn f U)
    (hf : ∀ z ∈ U, ∀ i,
      AnalyticAt ℂ (fun w => f (Function.update z i w)) (z i)) :
    AnalyticOnNhd ℂ f U := by sorry
