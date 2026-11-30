-- Prove2me | Theorems.hex_70.hex_d0.Thm_ProbabilityTheory_betaMarginal
-- name    : ProbabilityTheory.betaMarginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:20:50.775503+00:00
-- url     : https://prove2.me/theorems/70d0f934-b582-5ddb-8f54-9d7c81fe4966
-- title:
--   Probability Theory: beta Marginal
-- statement:
--   Marginalization of the Dirichlet density with respect to the `i` coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L168-L216
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean#L168-L216

module
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6b.hex_53.Def_Dirichlet_Real_Marginals
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.betaMarginal [Nontrivial ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) :
    Measure.map (fun u ↦ u i) (dirichletMeasure b) =
      betaMeasure (b i) (∑ j ∈ Finset.univ.erase i, b j) := by sorry
