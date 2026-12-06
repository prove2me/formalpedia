-- Prove2me | Theorems.hex_ab.hex_05.Thm_Kyprianou_Ch09_Games_sourceBVExponentStrictlyExceedsMeanV1
-- name    : Kyprianou.Ch09.Games.sourceBVExponentStrictlyExceedsMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:36:53.747741+00:00
-- url     : https://prove2.me/theorems/ab059b26-368b-5f6c-9e70-c215806c87b1
-- title:
--   Strict exponent comparison for the nontrivial jump source
-- statement:
--   The exponent at one exceeds the positive mean slope by strict Jensen for the nonconstant bounded-variation jump loss.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore

open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- In the bounded-variation model, strictly sublinear jump loss makes
the unit Laplace exponent strictly greater than the process mean. -/

theorem Kyprianou.Ch09.Games.sourceBVExponentStrictlyExceedsMeanV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (jumpMeasure : Measure ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hMean : Integrable (S 1) P) (hMeanP : 0 < ∫ w, S 1 w ∂P) :
    d - (∫ w, S 1 w ∂P) < ψ 1 := by sorry
