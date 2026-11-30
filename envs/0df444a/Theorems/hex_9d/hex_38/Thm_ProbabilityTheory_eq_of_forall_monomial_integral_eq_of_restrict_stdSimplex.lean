-- Prove2me | Theorems.hex_9d.hex_38.Thm_ProbabilityTheory_eq_of_forall_monomial_integral_eq_of_restrict_stdSimplex
-- name    : ProbabilityTheory.eq_of_forall_monomial_integral_eq_of_restrict_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:32.001366+00:00
-- url     : https://prove2.me/theorems/9d386616-3c11-59dc-905b-12486e82baa9
-- title:
--   Probability Theory: eq of forall monomial integral eq of restrict std Simplex
-- statement:
--   Finite Borel measures supported on the standard simplex are determined by their
--   monomial moments.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/MomentDetermination.lean#L38-L151
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/MomentDetermination.lean#L38-L151

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped Classical Topology
public section
noncomputable section
open ProbabilityTheory
open scoped ENNReal

theorem ProbabilityTheory.eq_of_forall_monomial_integral_eq_of_restrict_stdSimplex
    {α : Type*} [Fintype α]
    {μ ν : Measure (α → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ.restrict (Convexity.StdSimplex.coordinateSet ℝ α) = μ)
    (hν : ν.restrict (Convexity.StdSimplex.coordinateSet ℝ α) = ν)
    (h : ∀ m : α → ℕ, ∫ x, (∏ i, x i ^ m i) ∂μ = ∫ x, (∏ i, x i ^ m i) ∂ν) :
    μ = ν := by sorry
