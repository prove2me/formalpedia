-- Prove2me | Theorems.hex_6c.hex_38.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_esscher_strip
-- name    : LoeffenRenaud2010.Bridges.actual_avram_lower_exit_esscher_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:49.944198+00:00
-- url     : https://prove2.me/theorems/6c380662-5bb7-5de6-b41d-ac7b2fa0229e
-- title:
--   The actual Avram-model lower-exit Esscher transform
-- statement:
--   Push the original process to its canonical real path space and use the exact Chapter Eight scale family and lower-exit transform, then pull the measurable stopped payoff back.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_lower_exit_esscher_strip {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x θ : ℝ) (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hθφ : θ < φ) :
    (∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x w ∂P) =
      Real.exp (θ*x) * (1 + (q-X.ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
      (q-X.ψ θ)/(φ-θ)*W x := by
  sorry
