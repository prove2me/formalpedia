-- Prove2me | Theorems.hex_ac.hex_61.Thm_Formalism_L2_Th1_Top_OneLetterGaussInt_proof
-- name    : Formalism.L2.Th1.Top.OneLetterGaussInt_proof
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:21:53.423651+00:00
-- url     : https://prove2.me/theorems/ac61b4e6-9c8a-5815-9549-44a59d4883f6
-- title:
--   Top: One Letter Gauss Int proof
-- statement:
--   The Top construction uses the One Letter Gauss Int proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryIntProof.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/OneLetterGaussEveryIntProof.lean#L14-L14

import Definitions.hex_5e.hex_f4.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementA
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_89.hex_ae.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussEveryIntProof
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
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.Th1.Top.OneLetterGaussInt_proof : OneLetterGaussInt := by sorry
