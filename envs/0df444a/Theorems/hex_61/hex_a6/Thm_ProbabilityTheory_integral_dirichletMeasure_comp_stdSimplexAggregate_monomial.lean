-- Prove2me | Theorems.hex_61.hex_a6.Thm_ProbabilityTheory_integral_dirichletMeasure_comp_stdSimplexAggregate_monomial
-- name    : ProbabilityTheory.integral_dirichletMeasure_comp_stdSimplexAggregate_monomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:20:32.199791+00:00
-- url     : https://prove2.me/theorems/61a6f6d0-05e3-55a0-96d1-c8ea2f8d939d
-- title:
--   Probability Theory: integral dirichlet Measure comp std Simplex Aggregate monomial
-- statement:
--   Pushing a Dirichlet monomial forward under coordinate aggregation yields the
--   Dirichlet monomial for the aggregated parameters. This is the moment form of the
--   multinomial Chu–Vandermonde identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L48-L195
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L48-L195

module
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.integral_dirichletMeasure_comp_stdSimplexAggregate_monomial
    [Nonempty ι] {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (m : κ → ℕ) :
    ∫ u, (∏ k, stdSimplexAggregate f u k ^ m k) ∂(dirichletMeasure b) =
      ∫ v, (∏ k, v k ^ m k) ∂(dirichletMeasure (stdSimplexAggregate f b)) := by sorry
