-- Prove2me | Theorems.hex_9b.hex_b9.Thm_ProbabilityTheory_measurePreserving_stdSimplexAggregate_dirichletMeasure
-- name    : ProbabilityTheory.measurePreserving_stdSimplexAggregate_dirichletMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:48:07.707229+00:00
-- url     : https://prove2.me/theorems/9bb9abd3-e485-54b6-9846-056079a671c0
-- title:
--   Probability Theory: measure Preserving std Simplex Aggregate dirichlet Measure
-- statement:
--   Dirichlet measure is closed under marginalisation or coarsening: pushing
--   `dirichletMeasure b` forward along `stdSimplexAggregate f` gives the Dirichlet
--   measure for the aggregated parameter vector.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L200-L246
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L200-L246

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

theorem ProbabilityTheory.measurePreserving_stdSimplexAggregate_dirichletMeasure
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    MeasurePreserving (stdSimplexAggregate f)
      (dirichletMeasure b) (dirichletMeasure (stdSimplexAggregate f b)) := by sorry
