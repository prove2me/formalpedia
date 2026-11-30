-- Prove2me | Theorems.hex_8e.hex_1a.Thm_Formalism_MainNotions_G_ExtremalProjector_raising_kill_of_interface
-- name    : Formalism.MainNotions.G.ExtremalProjector.raising_kill_of_interface
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:39.413538+00:00
-- url     : https://prove2.me/theorems/8e1a4080-f558-541d-a2b6-ec94a67d8ecb
-- title:
--   Extremal Projector: raising kill of interface
-- statement:
--   The Extremal Projector construction uses the raising kill of interface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RaisingKillOfInterface.lean#L165-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RaisingKillOfInterface.lean#L165-L182

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_69.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RaisingKillOfInterface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ExtremalProjector.raising_kill_of_interface (hN : RestConn) (hC : RestComm) (hY : RestYB) (hK : RestKill) : SimpleRaisingKillsExtremalProjector := by sorry
