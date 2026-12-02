-- Prove2me | Theorems.hex_99.hex_4b.Thm_AvramDividend_Penalty2015_proposition12_6
-- name    : AvramDividend.Penalty2015.proposition12_6
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:24:37.605431+00:00
-- url     : https://prove2.me/theorems/994be9a4-de0b-5d19-a35c-2c66f4541e7d
-- title:
--   Proposition 12.6 (Stochastic comparison principle)
-- statement:
--   Let the upper candidate be a global stochastic supersolution. Let the lower candidate be a stochastic subsolution satisfying the endpoint regularity and admitting the uniformly integrable submartingale policies in IsPolicySubsolution. The upper candidate dominates the lower candidate everywhere. This is the corrected comparison principle; the policy premise prevents vacuous local subsolutions with an isolated upward jump.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 12.6.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem proposition12_6 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g h : ℝ → ℝ) (hg : IsLocalSupersolution L q K w g (Ici 0))
    (hh : IsPolicySubsolution L q K w h) (hreg : HJBRegularity K h) :
    ∀ x : ℝ, h x ≤ g x := by
  sorry

end AvramDividend.Penalty2015
