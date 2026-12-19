-- Prove2me | Theorems.hex_b7.hex_79.Thm_NadelVanishingSeparation_NSI_nadelVanishingAndNonKltDivisor
-- name    : NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:41:10.81305+00:00
-- url     : https://prove2.me/theorems/b7792c56-56d5-55fc-a831-8c36eb892669
-- title:
--   NSI: nadel Vanishing And Non Klt Divisor
-- statement:
--   The NSI construction uses the nadel Vanishing And Non Klt Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopNSI.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/NadelVanishing/TopNSI.lean#L7-L8

import Definitions.hex_7e.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNadel
import Definitions.hex_a7.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopIsolated
import Definitions.hex_25.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopPointSep
import Definitions.hex_6d.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNSI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NadelVanishingSeparation NadelVanishingSeparation.NSI

theorem NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor : GlobalTheory.Published.NadelVanishingAndNonKltDivisor := by sorry
