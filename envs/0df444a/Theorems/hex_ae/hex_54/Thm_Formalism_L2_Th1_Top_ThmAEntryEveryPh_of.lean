-- Prove2me | Theorems.hex_ae.hex_54.Thm_Formalism_L2_Th1_Top_ThmAEntryEveryPh_of
-- name    : Formalism.L2.Th1.Top.ThmAEntryEveryPh_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:44:29.238677+00:00
-- url     : https://prove2.me/theorems/ae54aa3e-8d80-5770-acb1-a35ef8d7dac0
-- title:
--   Top: Thm AEntry Every Ph of
-- statement:
--   The Top construction uses the Thm AEntry Every Ph of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryPh.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryPh.lean#L11-L21

import Definitions.hex_3f.hex_73.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementG
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_2d.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryPh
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

theorem Formalism.L2.Th1.Top.ThmAEntryEveryPh_of (hS : HypShape) : ThmAEntryEveryPh := by sorry
