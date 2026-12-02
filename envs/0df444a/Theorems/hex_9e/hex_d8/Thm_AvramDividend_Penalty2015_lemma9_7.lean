-- Prove2me | Theorems.hex_9e.hex_d8.Thm_AvramDividend_Penalty2015_lemma9_7
-- name    : AvramDividend.Penalty2015.lemma9_7
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:11:29.01642+00:00
-- url     : https://prove2.me/theorems/9ed8ef09-2c56-5a8a-baec-b289a0b73dd8
-- title:
--   Lemma 9.7 (Complete monotonicity of the band transform)
-- statement:
--   Suppose the band gain above the selected upper boundary is nonincreasing and bounded by its value at that boundary. The transform in equation (9.3) is completely monotone on the open ray to the right of the Laplace exponent's inverse at the discount rate.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 9.7.

import Definitions.hex_ff.hex_8c.Def_AvramDividend_Penalty2015_BandCriteria

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma9_7 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (lower upper : ℝ) (hLower : 0 ≤ lower) (hLevels : lower ≤ upper)
    (hImpulse : 0 < K → lower < upper) :
    let F := gerberFunction L q W w
    let G := bandGain K W F lower
    (∀ x : ℝ, upper < x → G x ≤ G upper) →
    AntitoneOn G (Ioi upper) →
    CompletelyMonotoneAbove (phi L q) (antitoneBandTransform L q W G upper) := by
  sorry

end AvramDividend.Penalty2015
