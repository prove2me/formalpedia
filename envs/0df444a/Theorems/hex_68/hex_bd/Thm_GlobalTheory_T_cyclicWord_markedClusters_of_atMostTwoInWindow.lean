-- Prove2me | Theorems.hex_68.hex_bd.Thm_GlobalTheory_T_cyclicWord_markedClusters_of_atMostTwoInWindow
-- name    : GlobalTheory.T.cyclicWord_markedClusters_of_atMostTwoInWindow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:52:52.700189+00:00
-- url     : https://prove2.me/theorems/68bd94ec-be13-57c7-ac0f-1765e2187637
-- title:
--   T: cyclic Word marked Clusters of at Most Two In Window
-- statement:
--   The T construction uses the cyclic Word marked Clusters of at Most Two In Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersOfAtMostTwoInWindow
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersOfAtMostTwoInWindowStatement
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

theorem GlobalTheory.T.cyclicWord_markedClusters_of_atMostTwoInWindow : ∀ {n : ℕ} (th : ZMod n → Prop) (L j : ℕ), 1 ≤ j → 2 * j + 1 ≤ L → 2 * j < n → WindowTwo th L → Clusters th j := by sorry
