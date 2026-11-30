-- Prove2me | Theorems.hex_6e.hex_05.Thm_DirichletTransform_tendsto_regCarlsonSPartialSum
-- name    : DirichletTransform.tendsto_regCarlsonSPartialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:32:53.518258+00:00
-- url     : https://prove2.me/theorems/6e050066-a65f-46ed-8779-5185bf4112be
-- title:
--   Dirichlet Transform: tendsto reg Carlson SPartial Sum
-- statement:
--   The partial-sum consequence of summability.  The unconditional version for all complex
--   parameters and nodes is `tendsto_regCarlsonSPartialSum_all`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L89-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L89-L94

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendsto_regCarlsonSPartialSum (z b : ι → ℂ)
    (h : Summable fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b) :
    Filter.Tendsto (fun N ↦ regCarlsonSPartialSum N z b) Filter.atTop
      (nhds (regCarlsonSSeries z b)) := by sorry
