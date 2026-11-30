-- Prove2me | Theorems.hex_55.hex_c0.Thm_MeasureTheory_stdSimplexCoordMap_split_eq
-- name    : MeasureTheory.stdSimplexCoordMap_split_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:14:50.012196+00:00
-- url     : https://prove2.me/theorems/55c0755f-fe1c-45aa-a3da-ff8fbab9e5bc
-- title:
--   Measure Theory: std Simplex Coord Map split eq
-- statement:
--   Equivalence of the nested-slice coordinate map and the directly scaled coordinate map.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L380-L428
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L380-L428

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical

theorem MeasureTheory.stdSimplexCoordMap_split_eq (i j : ι) (hij : i ≠ j)
    (t : ℝ) (v : {q : ι // q ≠ i} → ℝ) (h_sum : ∑ q, v q = 1) :
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    let e := stdSimplexDoubleComplementEquiv i j hij
    stdSimplexCoordMap j ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm
      (t, fun q : C ↦ (1 - t) * v (e.symm q))) =
    stdSimplexCoordMap i (fun q ↦ (1 - t) * v q) := by sorry
