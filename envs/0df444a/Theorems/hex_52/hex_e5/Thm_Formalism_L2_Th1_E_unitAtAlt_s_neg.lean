-- Prove2me | Theorems.hex_52.hex_e5.Thm_Formalism_L2_Th1_E_unitAtAlt_s_neg
-- name    : Formalism.L2.Th1.E.unitAtAlt.s_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:51:49.345133+00:00
-- url     : https://prove2.me/theorems/52e58608-da07-583c-9593-eabce364a031
-- title:
--   unit At Alt: s neg
-- statement:
--   The unit At Alt construction uses the s neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L50-L52

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem Formalism.L2.Th1.E.unitAtAlt.s_neg {a : K} (ha : ‖a‖ < 1) : ‖-a‖ < 1 := by sorry
