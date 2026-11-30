-- Prove2me | Theorems.hex_c7.hex_2f.Thm_GlobalTheory_HTW_winClusters
-- name    : GlobalTheory.HTW.winClusters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:15:09.119026+00:00
-- url     : https://prove2.me/theorems/c72f6dc5-6373-5089-b351-7a5fbdc07387
-- title:
--   HTW: win Clusters
-- statement:
--   The HTW construction uses the win Clusters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindow.lean#L21-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindow.lean#L21-L87

import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersOfAtMostTwoInWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.winClusters : ∀ {n : ℕ} (th : ZMod n → Prop) (L j : ℕ), 1 ≤ j → 2 * j + 1 ≤ L → 2 * j < n →
    WindowTwo th L → Clusters th j := by sorry
