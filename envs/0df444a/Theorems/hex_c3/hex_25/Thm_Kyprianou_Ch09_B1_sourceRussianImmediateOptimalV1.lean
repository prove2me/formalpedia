-- Prove2me | Theorems.hex_c3.hex_25.Thm_Kyprianou_Ch09_B1_sourceRussianImmediateOptimalV1
-- name    : Kyprianou.Ch09.B1.sourceRussianImmediateOptimalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:48.229462+00:00
-- url     : https://prove2.me/theorems/c3251fa8-d0be-51db-9015-d7b1b18f142e
-- title:
--   Immediate stopping for the source Russian option
-- statement:
--   For a bounded-variation source process X_t = d t − S_t and discount q at least d, the source Russian stopping value at x ≥ 0 is e^x and stopping at time zero attains it.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09.B1

/-- If the discount is at least the upward drift, zero is optimal in the
source Russian-option stopping problem. No atomlessness or scale
assumptions are needed for this pathwise argument. -/

theorem Kyprianou.Ch09.B1.sourceRussianImmediateOptimalV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q x : ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hq : d ≤ q) (hx : 0 ≤ x) :
    russianValue P F X q x = Real.exp x ∧
      (∫ ω, russianGain X q x (fun _ => 0) ω ∂P) = Real.exp x := by sorry
