-- Prove2me | Theorems.hex_8c.hex_1a.Thm_UpperTheory_Esk_ArchimedeanConjugationLemmas_infGL_aff
-- name    : UpperTheory.Esk.ArchimedeanConjugationLemmas.infGL_aff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:40:47.298758+00:00
-- url     : https://prove2.me/theorems/8c1abeeb-0307-517a-b719-7a4fe5aa13d1
-- title:
--   Archimedean Conjugation Lemmas: inf GL aff
-- statement:
--   The Archimedean Conjugation Lemmas construction uses the inf GL aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AffOneZero.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AffOneZero.lean#L30-L35

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Definitions.hex_e7.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Trzero
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinSmoothContinuous
import Definitions.hex_66.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PeriodicIntegralFundamentalDomainInvariant
import Definitions.hex_f5.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinPeriodDerivative
import Definitions.hex_81.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermUpperBlock
import Definitions.hex_96.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinConstantTermOfPeriodMeanOfUpperBlock
import Definitions.hex_e3.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermAutomorphy
import Definitions.hex_20.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinLieAlgebraAction
import Definitions.hex_14.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AffOneZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Eis
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ArchimedeanConjugationLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.ArchimedeanConjugationLemmas.infGL_aff (x : TR.Rinf F) : TR.infGL F 2 (aff 1 x) = aff 1 (TR.sInf F x) := by sorry
