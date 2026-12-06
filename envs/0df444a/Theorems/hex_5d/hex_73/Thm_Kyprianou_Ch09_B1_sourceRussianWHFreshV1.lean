-- Prove2me | Theorems.hex_5d.hex_73.Thm_Kyprianou_Ch09_B1_sourceRussianWHFreshV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWHFreshV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T01:44:18.79304+00:00
-- url     : https://prove2.me/theorems/5d730f66-ded0-561c-a672-c2905a927171
-- title:
--   Fresh Russian continuation from the Wiener–Hopf law
-- statement:
--   Use the actual independent extremum pair at an exponential horizon and the evaluated scale integral.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Measure.Prod
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1

/-- The fresh path kernel computed from the original exponential-clock
Wiener–Hopf laws of the actual Chapter 8 process. -/

theorem Kyprianou.Ch09.B1.sourceRussianWHFreshV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q z : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hVq : V q = W) (hq : 0 < q)
    (hφ : 1 < Phi ψ q)
    (hW : IsScale ψ q W) (hz : scaleZ q W z = q * W z)
    (hX : ∀ t, Measurable (D.X t))
    (hGood : ∀ᵐ w ∂P, D.X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => D.X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0) :
    ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => D.X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a)) := by sorry
