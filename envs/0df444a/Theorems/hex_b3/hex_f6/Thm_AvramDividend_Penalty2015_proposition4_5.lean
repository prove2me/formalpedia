-- Prove2me | Theorems.hex_b3.hex_f6.Thm_AvramDividend_Penalty2015_proposition4_5
-- name    : AvramDividend.Penalty2015.proposition4_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:16:19.444176+00:00
-- url     : https://prove2.me/theorems/b3f64dfb-00cd-5f9e-a914-faeea94c962a
-- title:
--   Proposition 4.5 (Affine value for sufficiently large reserves)
-- statement:
--   For a finite Lévy jump measure, the optimal value is affine with unit slope above some finite nonnegative reserve level. This is the quantitative assertion (4.6), expressing eventual optimal lump-sum dividends.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 4.5.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition4_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hν : L.ν (Iio (0 : ℝ)) < ⊤) :
    let v := optimalValue L .through q K w
    ∃ y ≥ 0, ∀ x ≥ y, v x = x - y + v y := by
  sorry

end AvramDividend.Penalty2015
