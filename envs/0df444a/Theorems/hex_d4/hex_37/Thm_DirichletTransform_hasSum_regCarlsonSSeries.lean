-- Prove2me | Theorems.hex_d4.hex_37.Thm_DirichletTransform_hasSum_regCarlsonSSeries
-- name    : DirichletTransform.hasSum_regCarlsonSSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:01:15.747655+00:00
-- url     : https://prove2.me/theorems/d437a7bf-35b3-4ecf-84de-6588d535821b
-- title:
--   Dirichlet Transform: has Sum reg Carlson SSeries
-- statement:
--   The exponential generating series sums to the continued `S` function for all complex
--   parameters and nodes, without an integral-convergence hypothesis.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L66-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L66-L70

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

theorem DirichletTransform.hasSum_regCarlsonSSeries (z b : ι → ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b)
      (regCarlsonSSeries z b) := by sorry
