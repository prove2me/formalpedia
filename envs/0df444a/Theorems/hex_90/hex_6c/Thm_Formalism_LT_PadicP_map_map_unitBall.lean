-- Prove2me | Theorems.hex_90.hex_6c.Thm_Formalism_LT_PadicP_map_map_unitBall
-- name    : Formalism.LT.PadicP.map_map_unitBall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T09:52:06.130036+00:00
-- url     : https://prove2.me/theorems/906c4327-7b0f-402e-b0d4-f165a7cab492
-- title:
--   Padic P: map map unit Ball
-- statement:
--   The Padic P construction uses the map map unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/IsHomOfSubstEqSmul.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/IsHomOfSubstEqSmul.lean#L36-L39

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_31.hex_08.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_IsHomOfSubstEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.LT Formalism.LT.PadicP
open Formalism.G

theorem Formalism.LT.PadicP.map_map_unitBall (p : ℕ) [Fact p.Prime] (F : FormalGroup (unitBall ℚ_[p])) :
    (F.map (unitBallEquiv p).toRingHom).map PadicInt.Coe.ringHom = F.map (unitBall ℚ_[p]).subtype := by sorry
