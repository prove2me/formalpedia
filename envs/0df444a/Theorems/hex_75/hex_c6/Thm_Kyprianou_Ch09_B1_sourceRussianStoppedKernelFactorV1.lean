-- Prove2me | Theorems.hex_75.hex_c6.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedKernelFactorV1
-- name    : Kyprianou.Ch09.B1.sourceRussianStoppedKernelFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T22:30:30.627595+00:00
-- url     : https://prove2.me/theorems/75c699de-c49a-586b-98da-d3fef4ad4bcc
-- title:
--   Stopped Russian continuation factorisation
-- statement:
--   Use the pathwise maximum restart, the stopped-state product law and exponential memorylessness to identify the continuation integral.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- The original Russian tail-payoff kernel along a valid path factors
at a restart time into the exponentiated position and the fresh path
kernel started at the genuine current drawdown. -/

theorem Kyprianou.Ch09.B1.sourceRussianStoppedKernelFactorV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : ∀ᵐ w ∂P, τ w ≠ ⊤)
    (q x z : ℝ) (W : ℝ → ℝ) (hq : 0 < q) (hZ : Continuous (scaleZ q W))
    (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0) :
    let ρ := P.map (fun w t => X t w)
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w, max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w))
    let V := fun w u => X (T w + u) w - X (T w) w
    let K := fun w t => H ((x,fun u => X u w),t)
    let C := fun w => russianGain X q x τ w * scaleZ q W
      (z - (max x (pathSupAt X (τ w) w) - X (T w) w))
    Measurable U → Measurable V →
    P.map (fun w => (U w, V w)) = (P.map U).prod ρ →
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂ρ) =
      ENNReal.ofReal (Real.exp a * scaleZ q W (z-a))) →
    AEMeasurable C P ∧
      (∫⁻ w, ∫⁻ t in Ioi (T w : ℝ), K w t ∂expMeasure q ∂P) =
        ∫⁻ w, ENNReal.ofReal (C w) ∂P := by sorry
