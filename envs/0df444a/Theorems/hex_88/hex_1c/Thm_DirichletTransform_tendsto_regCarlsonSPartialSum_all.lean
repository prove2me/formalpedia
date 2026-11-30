-- Prove2me | Theorems.hex_88.hex_1c.Thm_DirichletTransform_tendsto_regCarlsonSPartialSum_all
-- name    : DirichletTransform.tendsto_regCarlsonSPartialSum_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:52.287581+00:00
-- url     : https://prove2.me/theorems/881cfc36-7b66-5ed3-a121-6744d7e051f5
-- title:
--   Dirichlet Transform: tendsto reg Carlson SPartial Sum all
-- statement:
--   The partial sums converge to the entire regularized `S` function at every complex
--   parameter and node vector.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L98-L101
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L98-L101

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

theorem DirichletTransform.tendsto_regCarlsonSPartialSum_all (z b : ι → ℂ) :
    Filter.Tendsto (fun N ↦ regCarlsonSPartialSum N z b) Filter.atTop
      (nhds (regCarlsonSSeries z b)) := by sorry
