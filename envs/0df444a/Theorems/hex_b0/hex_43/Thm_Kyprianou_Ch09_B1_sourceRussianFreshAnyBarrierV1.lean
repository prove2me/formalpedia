-- Prove2me | Theorems.hex_b0.hex_43.Thm_Kyprianou_Ch09_B1_sourceRussianFreshAnyBarrierV1
-- name    : Kyprianou.Ch09.B1.sourceRussianFreshAnyBarrierV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:22:51.623906+00:00
-- url     : https://prove2.me/theorems/b0438879-9141-52d5-8a8d-2309129b062a
-- title:
--   Fresh Russian-option kernel at any positive barrier
-- statement:
--   Factor the independent maximum and infimum at the exponential clock and evaluate the fresh drawdown transform in scale coordinates.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1

/-- The fresh path kernel computed from the original exponential-clock
Wiener–Hopf laws of the actual Chapter 8 process. -/

theorem Kyprianou.Ch09.B1.sourceRussianFreshAnyBarrierV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q z : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hVq : V q = W) (hq : 0 < q)
    (hφ : 1 < Phi ψ q)
    (hW : IsScale ψ q W) (hGap : q * W z ≤ scaleZ q W z)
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
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a) +
          Real.exp ((1-Phi ψ q)*a) * ((scaleZ q W z - q*W z)/(Phi ψ q-1))) := by sorry
