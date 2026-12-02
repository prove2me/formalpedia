-- Prove2me | Theorems.hex_96.hex_04.Thm_AvramDividend_Penalty2015_proposition4_7
-- name    : AvramDividend.Penalty2015.proposition4_7
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:17:55.73517+00:00
-- url     : https://prove2.me/theorems/960422bd-6823-568f-b906-282bc4fe438c
-- title:
--   Proposition 4.7 (Controlled supersolution dual representation)
-- statement:
--   On each nonempty closed interval of nonnegative reserves, the optimal value belongs to the class of controlled supersolutions and is its pointwise minimum on the interval.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 4.7.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition4_7 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
 :
    let v := optimalValue L .through q K w
    ∀ I : Set ℝ, I.Nonempty → IsClosed I → OrdConnected I → I ⊆ Ici 0 →
      IsControlledSupersolution L .through q K w v I ∧
      ∀ H : ℝ → ℝ, IsControlledSupersolution L .through q K w H I →
        ∀ x ∈ I, v x ≤ H x := by
  sorry

end AvramDividend.Penalty2015
