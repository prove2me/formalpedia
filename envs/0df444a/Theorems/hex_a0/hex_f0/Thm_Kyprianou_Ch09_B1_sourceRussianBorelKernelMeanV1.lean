-- Prove2me | Theorems.hex_a0.hex_f0.Thm_Kyprianou_Ch09_B1_sourceRussianBorelKernelMeanV1
-- name    : Kyprianou.Ch09.B1.sourceRussianBorelKernelMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:36.733923+00:00
-- url     : https://prove2.me/theorems/a0f0d797-9f87-58cc-ac69-f1255a88a0fd
-- title:
--   Transfer of the original clock mean to a Borel path kernel
-- statement:
--   The computed mean for the true original-clock payoff equals the nonnegative Borel path-kernel mean on paths of the source process.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

/-- Transfer the computed Bochner mean of the real clock payoff to the
nonnegative Borel path-kernel mean. This does not assert measurability of
the full set of valid sample paths in the raw product path space. -/

theorem Kyprianou.Ch09.B1.sourceRussianBorelKernelMeanV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ) [SFinite ν]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H) (z : ℝ)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (v : ℝ → ℝ) (hv : ∀ a ≥ 0, 0 < v a)
    (hMean : ∀ a ≥ 0,
      (∫ p : Ω × ℝ,
        let M := max a (sSup ((fun s : ℝ≥0 => X s p.1) '' Icc 0 p.2.toNNReal))
        if z < M - X p.2.toNNReal p.1 then Real.exp M else 0 ∂P.prod ν) = v a) :
    let ρ := P.map (fun w t => X t w)
    ∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂ν ∂ρ) = ENNReal.ofReal (v a) := by sorry
