-- Prove2me | Theorems.hex_a9.hex_0a.Thm_Formalism_L2_Th1_Top_ThmSEveryH_of
-- name    : Formalism.L2.Th1.Top.ThmSEveryH_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:37:46.162469+00:00
-- url     : https://prove2.me/theorems/a90a0800-826e-40a3-8d81-a47238be36ee
-- title:
--   Top: Thm SEvery H of
-- statement:
--   The Top construction uses the Thm SEvery H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussTranslateOfCmCase.lean#L114-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussTranslateOfCmCase.lean#L114-L131

import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementJ
import Definitions.hex_cd.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementE
import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.H (CmOK)

theorem Formalism.L2.Th1.Top.ThmSEveryH_of (hX : StructureTheoremCM) (hN : LTNormExists) (hK : uniformGaussModelConditionEquivalent) : ThmSEveryH := by sorry
