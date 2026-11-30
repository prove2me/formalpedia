-- Prove2me | Theorems.hex_4e.hex_a7.Thm_SeveralComplexVariables_hasSum_pi_geometric
-- name    : SeveralComplexVariables.hasSum_pi_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:12:07.0725+00:00
-- url     : https://prove2.me/theorems/4ea77384-8680-402f-9681-b1e48664cd74
-- title:
--   Several Complex Variables: has Sum pi geometric
-- statement:
--   The multivariable geometric series sums to the product of its one-variable sums.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L86-L116
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L86-L116

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasSum_pi_geometric {K : Type*} [NormedField K] [CompleteSpace K]
    {d : ℕ} (x : Fin d → K) (hx : ∀ i, ‖x i‖ < 1) :
    HasSum (fun m : Fin d → ℕ => ∏ i, x i ^ m i) (∏ i, (1 - x i)⁻¹) := by sorry
