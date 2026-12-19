-- Prove2me | Theorems.hex_6a.hex_1f.Thm_NadelVanishingSeparation_NSI_isolatedNonKltDivisor
-- name    : NadelVanishingSeparation.NSI.isolatedNonKltDivisor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:35:33.03766+00:00
-- url     : https://prove2.me/theorems/6a1f8afc-04a5-554c-b79a-6d5856435f87
-- title:
--   NSI: isolated Non Klt Divisor
-- statement:
--   The NSI construction uses the isolated Non Klt Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopIsolated.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopIsolated.lean#L6-L7

import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedNonKltDivisorOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_a7.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopIsolated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NadelVanishingSeparation NadelVanishingSeparation.NSI

theorem NadelVanishingSeparation.NSI.isolatedNonKltDivisor : GlobalTheory.Published.IsolatedNonKltDivisor := by sorry
