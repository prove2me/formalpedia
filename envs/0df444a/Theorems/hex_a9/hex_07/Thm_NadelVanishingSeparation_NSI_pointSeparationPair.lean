-- Prove2me | Theorems.hex_a9.hex_07.Thm_NadelVanishingSeparation_NSI_pointSeparationPair
-- name    : NadelVanishingSeparation.NSI.pointSeparationPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:34:52.586788+00:00
-- url     : https://prove2.me/theorems/a9075fdb-38c7-58f9-bb66-3e0a53febbaf
-- title:
--   NSI: point Separation Pair
-- statement:
--   The NSI construction uses the point Separation Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopPointSep.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopPointSep.lean#L6-L7

import Definitions.hex_53.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointSeparationPairOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_25.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopPointSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NadelVanishingSeparation NadelVanishingSeparation.NSI

theorem NadelVanishingSeparation.NSI.pointSeparationPair : GlobalTheory.Published.PointSeparationPair := by sorry
