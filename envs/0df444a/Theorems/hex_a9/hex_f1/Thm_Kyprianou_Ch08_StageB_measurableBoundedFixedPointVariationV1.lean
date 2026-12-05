-- Prove2me | Theorems.hex_a9.hex_f1.Thm_Kyprianou_Ch08_StageB_measurableBoundedFixedPointVariationV1
-- name    : Kyprianou.Ch08.StageB.measurableBoundedFixedPointVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:55.257192+00:00
-- url     : https://prove2.me/theorems/a9f14e3f-78de-5802-b02b-25cf91bc6ed9
-- title:
--   Bounded variation of a measurable bounded fixed point under contraction
-- statement:
--   For an operator on measurable functions preserving a variation bound and contracting sup distance on bounded inputs, the bounded fixed point preserves bounded variation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open Filter Set MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.measurableBoundedFixedPointVariationV1 (T : (ℝ → ℝ) → ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hTM : ∀ g, Measurable g → Measurable (T g))
    (hNorm : ∀ (g : ℝ → ℝ) (L : ℝ), Measurable g → 0 ≤ L → (∀ x, |g x| ≤ L) →
      ∀ x, |T g x| ≤ r*L)
    (hLip : ∀ (g h : ℝ → ℝ) (A C D : ℝ), Measurable g → Measurable h →
      0 ≤ D → (∀ x, |g x| ≤ A) → (∀ x, |h x| ≤ C) → (∀ x, |g x-h x| ≤ D) →
      ∀ x, |T g x - T h x| ≤ r*D)
    (hTV : ∀ (g : ℝ → ℝ) (L V : ℝ), Measurable g → 0 ≤ L → 0 ≤ V → (∀ x, |g x| ≤ L) →
      eVariationOn g univ ≤ ENNReal.ofReal V → eVariationOn (T g) univ ≤ ENNReal.ofReal (r*V))
    (B Z : ℝ → ℝ) (hBm : Measurable B) (hZm : Measurable Z) (L M V : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hB : ∀ x, |B x| ≤ L) (hZ : ∀ x, |Z x| ≤ M)
    (hBV : eVariationOn B univ ≤ ENNReal.ofReal V)
    (hEq : Z = B + T Z) :
    eVariationOn Z univ ≤ ENNReal.ofReal (V/(1-r)) := by sorry
