-- Prove2me | Theorems.hex_bb.hex_75.Thm_NadelVanishingSeparation_NSI_nadelVanishingPair
-- name    : NadelVanishingSeparation.NSI.nadelVanishingPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:56:08.369668+00:00
-- url     : https://prove2.me/theorems/bb75617a-1805-56c8-9945-8c8260175ef0
-- title:
--   NSI: nadel Vanishing Pair
-- statement:
--   The NSI construction uses the nadel Vanishing Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopNadel.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopNadel.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_6e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_NadelVanishingPairsOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_7e.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNadel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NadelVanishingSeparation NadelVanishingSeparation.NSI

theorem NadelVanishingSeparation.NSI.nadelVanishingPair : GlobalTheory.Published.NadelVanishingPair := by sorry
