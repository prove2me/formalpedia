-- Prove2me | Theorems.hex_b8.hex_ba.Thm_Formalism_IndefR_Tow_SobPf_haarExists_holds
-- name    : Formalism.IndefR.Tow.SobPf.haarExists_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:37.762899+00:00
-- url     : https://prove2.me/theorems/b8ba93a5-253b-5ba1-97d3-61398a5eb931
-- title:
--   Sob Pf: haar Exists holds
-- statement:
--   The Sob Pf construction uses the haar Exists holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfHaar.lean#L115-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfHaar.lean#L115-L161

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_96.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfBdd
import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.haarExists_holds : HaarExists := by sorry
