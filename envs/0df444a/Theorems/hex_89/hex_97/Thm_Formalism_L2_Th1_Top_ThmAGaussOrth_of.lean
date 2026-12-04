-- Prove2me | Theorems.hex_89.hex_97.Thm_Formalism_L2_Th1_Top_ThmAGaussOrth_of
-- name    : Formalism.L2.Th1.Top.ThmAGaussOrth_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:22:40.602572+00:00
-- url     : https://prove2.me/theorems/8997ffe2-05e8-53f7-9525-6241c9a03fd7
-- title:
--   Top: Thm AGauss Orth of
-- statement:
--   The Top construction uses the Thm AGauss Orth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryOrthOf.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryOrthOf.lean#L75-L79

import Definitions.hex_e1.hex_4b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementB
import Definitions.hex_0c.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthShapeOne
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_05.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryOrthOf
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_00.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_cm2
import Theorems.hex_5d.hex_b8.Thm_ReciprocityTheory_ChartRestriction_L1_cm3
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.Th1.Top.ThmAGaussOrth_of (h : ThmAGaussEveryOrth) : ThmAGaussOrth := by sorry
