-- Prove2me | Theorems.hex_c6.hex_32.Thm_GlobalTheory_noThree_of_windowTwo
-- name    : GlobalTheory.noThree_of_windowTwo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:33.565919+00:00
-- url     : https://prove2.me/theorems/c6327fe9-11be-5a23-8dc0-6a9df5469e90
-- title:
--   Global Theory: no Three of window Two
-- statement:
--   The Global Theory construction uses the no Three of window Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordNoThreeMarkedOfAtMostTwoInWindow.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordNoThreeMarkedOfAtMostTwoInWindow.lean#L10-L22

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem GlobalTheory.noThree_of_windowTwo : ∀ {n : ℕ} (th : ZMod n → Prop) (L : ℕ),
    3 ≤ L → _root_.GlobalTheory.HTW.WindowTwo th L →
    _root_.GlobalTheory.HTW.NoThree th ∧ ∃ i, ¬ th i := by sorry
