-- Prove2me | Theorems.hex_b1.hex_47.Thm_Formalism_IndefR_Tow_SobPf_sobChart_holds
-- name    : Formalism.IndefR.Tow.SobPf.sobChart_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:18.621556+00:00
-- url     : https://prove2.me/theorems/b14718d9-5569-53ac-9241-a9133ad1a5da
-- title:
--   Sob Pf: sob Chart holds
-- statement:
--   The Sob Pf construction uses the sob Chart holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfChart.lean#L136-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfChart.lean#L136-L136

import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
import Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped NNReal
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf

theorem Formalism.IndefR.Tow.SobPf.sobChart_holds : SobChart := by sorry
