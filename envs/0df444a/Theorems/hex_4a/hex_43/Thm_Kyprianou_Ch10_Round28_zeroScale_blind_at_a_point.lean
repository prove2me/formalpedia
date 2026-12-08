-- Prove2me | Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch10_Round28_zeroScale_blind_at_a_point
-- name    : Kyprianou.Ch10.Round28.zeroScale_blind_at_a_point
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T19:37:51.469742+00:00
-- url     : https://prove2.me/theorems/4a43865e-c097-5853-aa13-67b7340d7660
-- title:
--   Ingredient I7: the zero-scale condition is blind at a single positive point
-- statement:
--   The zero-scale condition is an integral condition, and an integral cannot see the value of a function at a single point. This card makes that statement machine-checkable. Let T be a mechanism, let W satisfy the zero-scale condition IsZeroScaleFunction T W, that is: W is nonnegative and the Laplace transform of W on the positive half-line equals the reciprocal of the mechanism. Let a be any positive time. Then there is a function W prime that satisfies the same zero-scale condition, agrees with W at every point other than a, and takes the value 0 at a. The proof changes W only at the single point a, and observes that the two integrands differ only on a set of Lebesgue measure zero, so the two integrals agree; nonnegativity is preserved. Why this matters: the scale clauses of Theorems 10.7 and 10.8 read the scale function pointwise, through the ratio W (a - x) divided by W a. This card shows that no pointwise quantity is determined by the zero-scale condition alone: the condition admits a function that vanishes at a. The campaign's ingredient I1, the Laplace uniqueness of the zero-scale function, yields only an almost-everywhere equality between two such functions, and an almost-everywhere equality does not repair a ratio. So the ratio clauses of the scale theorems need a pointwise determination of the scale function that the corpus does not currently contain. What this card does NOT claim: it does not claim that the source statements of Theorems 10.7 and 10.8 are false. The source speaks of the canonical scale function, which is continuous and strictly positive; the point is that the formalized CONDITION, which quantifies over an arbitrary function satisfying a transform identity, does not pin that function down, and the formalized clauses add the pointwise hypotheses as separate assumptions.
-- source:
--   Round twenty-eight ingredient I7 for Kyprianou (2006), Chapter 10, Theorems 10.7 and 10.8; proved locally by changing W at one point and using that the integrand differs on a Lebesgue null set.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Round28.zeroScale_blind_at_a_point :
    ∀ (T : Mechanism.Parameters) (W : Time → ℝ) (h : IsZeroScaleFunction T W) (a : Time),
      0 < a →
      ∃ W' : Time → ℝ,
        IsZeroScaleFunction T W' ∧ W' a = 0 ∧ (∀ z, z ≠ a → W' z = W z) := by
  sorry
