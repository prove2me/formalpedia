-- Prove2me | Theorems.hex_74.hex_12.Thm_SeveralComplexVariables_polydiscCauchySeries_apply
-- name    : SeveralComplexVariables.polydiscCauchySeries_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:14.729045+00:00
-- url     : https://prove2.me/theorems/7412e694-be6c-44b4-969f-04550ee58b6e
-- title:
--   Several Complex Variables: polydisc Cauchy Series apply
-- statement:
--   Evaluation of the homogeneous terms of `polydiscCauchySeries` on the diagonal.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L161-L166
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L161-L166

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
omit [CompleteSpace E]

theorem SeveralComplexVariables.polydiscCauchySeries_apply {d n : ℕ} (f : (Fin d → ℂ) → E)
    (c h : Fin d → ℂ) (R : ℝ) :
    polydiscCauchySeries f c R n (fun _ => h) =
      ∑ m : Finset.Nat.antidiagonalTuple d n,
        (∏ i, h i ^ (m : Fin d → ℕ) i) • polydiscCauchyCoeff f c R m := by sorry
