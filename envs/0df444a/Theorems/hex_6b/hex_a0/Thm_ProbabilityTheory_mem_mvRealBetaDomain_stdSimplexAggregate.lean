-- Prove2me | Theorems.hex_6b.hex_a0.Thm_ProbabilityTheory_mem_mvRealBetaDomain_stdSimplexAggregate
-- name    : ProbabilityTheory.mem_mvRealBetaDomain_stdSimplexAggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:05:32.256893+00:00
-- url     : https://prove2.me/theorems/6ba046f0-e64c-53d8-a77b-eda2bf6947ae
-- title:
--   Probability Theory: mem mv Real Beta Domain std Simplex Aggregate
-- statement:
--   Aggregating a Dirichlet parameter vector along a surjection stays in the
--   positive parameter domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L34-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L34-L38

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

theorem ProbabilityTheory.mem_mvRealBetaDomain_stdSimplexAggregate
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    stdSimplexAggregate f b ∈ mvRealBetaDomain := by sorry
