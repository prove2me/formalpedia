-- Prove2me | Theorems.hex_6b.hex_b7.Thm_ProbabilityTheory_integrable_of_continuous_of_restrict_stdSimplex
-- name    : ProbabilityTheory.integrable_of_continuous_of_restrict_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:07:44.199604+00:00
-- url     : https://prove2.me/theorems/6bb7f1c9-4744-5b44-967f-667fb0e2022b
-- title:
--   Probability Theory: integrable of continuous of restrict std Simplex
-- statement:
--   A continuous real function is integrable against a finite measure supported on the simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/MomentDetermination.lean#L28-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/MomentDetermination.lean#L28-L34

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

theorem ProbabilityTheory.integrable_of_continuous_of_restrict_stdSimplex
    {α : Type*} [Fintype α] {μ : Measure (α → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ.restrict (Convexity.StdSimplex.coordinateSet ℝ α) = μ) {g : (α → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g μ := by sorry
