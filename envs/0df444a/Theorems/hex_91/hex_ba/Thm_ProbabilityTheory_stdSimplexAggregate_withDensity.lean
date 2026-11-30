-- Prove2me | Theorems.hex_91.hex_ba.Thm_ProbabilityTheory_stdSimplexAggregate_withDensity
-- name    : ProbabilityTheory.stdSimplexAggregate_withDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:06:59.890435+00:00
-- url     : https://prove2.me/theorems/91bad3cb-b5a8-5309-a6c3-6f3034ddfb3b
-- title:
--   Probability Theory: std Simplex Aggregate with Density
-- statement:
--   Coordinate aggregation restated via the explicit density, unfolding
--   `measurePreserving_stdSimplexAggregate_dirichletMeasure` in terms of `stdSimplexMeasure` and
--   `dirichletPdf` directly rather than the bundled `dirichletMeasure`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L251-L258
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Aggregation.lean#L251-L258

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

theorem ProbabilityTheory.stdSimplexAggregate_withDensity
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    Measure.map (stdSimplexAggregate f)
      (stdSimplexMeasure.withDensity (fun u ↦ ENNReal.ofReal (dirichletPdfReal b u))) =
      stdSimplexMeasure.withDensity
        (fun v ↦ ENNReal.ofReal (dirichletPdfReal (stdSimplexAggregate f b) v)) := by sorry
