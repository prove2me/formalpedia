-- Prove2me | Theorems.hex_b4.hex_cd.Thm_GlobalTheory_T_cyclicWord_noThreeMarked_of_atMostTwoInWindow
-- name    : GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostTwoInWindow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:28:35.589858+00:00
-- url     : https://prove2.me/theorems/b4cd30a5-50cd-5192-84d9-963b0fa9fd61
-- title:
--   T: cyclic Word no Three Marked of at Most Two In Window
-- statement:
--   The T construction uses the cyclic Word no Three Marked of at Most Two In Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindow
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordNoThreeMarkedOfAtMostTwoInWindowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclicWord_noThreeMarked_of_atMostTwoInWindow : ∀ {n : ℕ} (th : ZMod n → Prop) (L : ℕ), 3 ≤ L → WindowTwo th L → NoThree th ∧ ∃ i, ¬ th i := by sorry
