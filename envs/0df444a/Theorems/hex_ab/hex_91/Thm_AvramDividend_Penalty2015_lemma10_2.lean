-- Prove2me | Theorems.hex_ab.hex_91.Thm_AvramDividend_Penalty2015_lemma10_2
-- name    : AvramDividend.Penalty2015.lemma10_2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:24:00.263163+00:00
-- url     : https://prove2.me/theorems/ab9111f5-c263-5a60-992c-c8779509c86b
-- title:
--   Lemma 10.2 (Generator before the stopping boundary)
-- statement:
--   The mixed reward has nonpositive discounted generator before the dividend stopping boundary at zero cost, and before the waiting stopping boundary at positive cost.
--
--   This conditional result retains the original strong mixed-reward hypothesis (7.6). Its derivation from a general positive-fee first band is not supplied by the corrected Lemma 7.1.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 10.2.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem lemma10_2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f) :
    let A := if K = 0 then mixedAlpha L q K W f else waitingAlpha L q W f
    ∀ u : ℝ, 0 < u → ENNReal.ofReal u < A → penaltyGenerator L q 0 f f u ≤ 0 := by
  sorry

end AvramDividend.Penalty2015
