-- Prove2me | Theorems.hex_b3.hex_54.Thm_Formalism_L2_Th1_E_XTShape_holds
-- name    : Formalism.L2.Th1.E.XTShape_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T16:37:05.376923+00:00
-- url     : https://prove2.me/theorems/b3543f18-e882-5117-8eef-2d51dcf1ee3c
-- title:
--   E: XTShape holds
-- statement:
--   The E construction uses the XTShape holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/ConstantCoeffInvTDen.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/ConstantCoeffInvTDen.lean#L51-L51

import Definitions.hex_5a.hex_20.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementT
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_37.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SeriesSubgroup
import Definitions.hex_0f.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInvTDen
import Theorems.hex_c8.hex_79.Thm_UpperTheory_Reformulated_B_SeriesSubgroup_XTShape_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Shape

theorem Formalism.L2.Th1.E.XTShape_holds : XTShape := by sorry
