-- Prove2me | Theorems.hex_84.hex_01.Thm_UpperTheory_Gal_projectedFormsSystemPart_red2_alt
-- name    : UpperTheory.Gal.projectedFormsSystemPart.red2_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T03:23:07.281616+00:00
-- url     : https://prove2.me/theorems/8401c2d4-312f-52c6-b0fb-c04b9cd6113a
-- title:
--   projected Forms System Part: red2 alt
-- statement:
--   The projected Forms System Part construction uses the red2 alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/EndPtOf.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/EndPtOf.lean#L160-L172

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_05.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_OffSelf
import Definitions.hex_1a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicPointGalois
import Definitions.hex_34.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_BFixOf
import Definitions.hex_1f.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TNiceSmall
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
import Definitions.hex_66.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ArithmeticPointClassicality
import Definitions.hex_f5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_EndPtOf
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_6f.hex_cc.Thm_Formalism_MainNotions_Pf14_w_ne
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_75.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_w_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J UpperTheory.V.Th
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart

theorem UpperTheory.Gal.projectedFormsSystemPart.red2_alt :
    GlobalTheory.Published.GlobalArtinReciprocity → _root_.UpperTheory.V.Th.DenseThresholdMainCase → _root_.UpperTheory.Gal.projectedFormsSystemPart.Red2Alt := by sorry
