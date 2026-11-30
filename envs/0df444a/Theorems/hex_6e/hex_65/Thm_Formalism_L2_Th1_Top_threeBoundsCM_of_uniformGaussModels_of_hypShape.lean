-- Prove2me | Theorems.hex_6e.hex_65.Thm_Formalism_L2_Th1_Top_threeBoundsCM_of_uniformGaussModels_of_hypShape
-- name    : Formalism.L2.Th1.Top.threeBoundsCM_of_uniformGaussModels_of_hypShape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:45:10.32352+00:00
-- url     : https://prove2.me/theorems/6e65e3c2-8d5f-544d-93ef-6aed90a36f70
-- title:
--   Top: three Bounds CM of uniform Gauss Models of hyp Shape
-- statement:
--   The Top construction uses the three Bounds CM of uniform Gauss Models of hyp Shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/GaussFormCMOfUniformGaussModelsOfHypShape.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/GaussFormCMOfUniformGaussModelsOfHypShape.lean#L37-L48

import Definitions.hex_d7.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementF
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_c7.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_GaussFormCMOfUniformGaussModelsOfHypShape
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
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
open Formalism.L2.Th1.CM (cm4)

theorem Formalism.L2.Th1.Top.threeBoundsCM_of_uniformGaussModels_of_hypShape (hK : uniformGaussModelConditionReformulated) (hS : HypShape) : ThreeBoundsCM := by sorry
