-- Prove2me | Theorems.hex_84.hex_20.Thm_Kyprianou_Ch09_B1_sourceRussianValueConvexV1
-- name    : Kyprianou.Ch09.B1.sourceRussianValueConvexV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:41.45775+00:00
-- url     : https://prove2.me/theorems/84202093-2f20-51da-9379-38763f242153
-- title:
--   Convexity of the source Russian stopping value
-- statement:
--   If the expected finite-stop rewards are integrable and bounded above at each nonnegative initial level, the source Russian stopping value is convex.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Convexity of the actual Russian value follows by integrating the
pointwise convex gain and taking the supremum over the same stopping
class at each initial level. -/

theorem Kyprianou.Ch09.B1.sourceRussianValueConvexV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ)
    (hInt : ∀ (x : ℝ) (τ : Ω → WithTop ℝ≥0), 0 ≤ x →
      AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P)
    (hBound : ∀ x : ℝ, 0 ≤ x → BddAbove {z : ℝ |
      ∃ τ : Ω → WithTop ℝ≥0, AdmissibleFiniteStop P F τ ∧
        z = ∫ ω, russianGain X q x τ ω ∂P}) :
    ConvexOn ℝ (Ici 0) (russianValue P F X q) := by sorry
