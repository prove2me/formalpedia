-- Prove2me | Theorems.hex_80.hex_53.Thm_AvramDividend_Penalty2015_proposition3_1
-- name    : AvramDividend.Penalty2015.proposition3_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:13:10.406205+00:00
-- url     : https://prove2.me/theorems/805374a6-bfc1-5d5f-a72b-f96394ea4831
-- title:
--   Proposition 3.1 (Dynamic programming and value supermartingale)
-- statement:
--   At each stopping time the optimal value equals the supremum of expected net dividends before ruin and discounted optimal continuation value. Under every admissible policy, the accumulated net receipts and stopped optimal continuation value form a supermartingale.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 3.1.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition3_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
 :
    let v := optimalValue L .through q K w
    (∀ (x : ℝ), 0 ≤ x → ∀ T : Ω → ℝ≥0∞, IsStoppingTime 𝓕 T →
      v x = sSup {r : ℝ | ∃ D : ℝ≥0 → Ω → ℝ,
        IsPolicy L q K x D ∧ r = ∫ ω, continuationCash L .through q K x w v D T ω ∂P}) ∧
    (∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      Supermartingale (controlledValueProcess L .through q K x w v D) 𝓕 P) := by
  sorry

end AvramDividend.Penalty2015
