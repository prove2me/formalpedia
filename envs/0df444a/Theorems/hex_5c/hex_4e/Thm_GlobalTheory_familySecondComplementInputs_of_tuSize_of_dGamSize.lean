-- Prove2me | Theorems.hex_5c.hex_4e.Thm_GlobalTheory_familySecondComplementInputs_of_tuSize_of_dGamSize
-- name    : GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:06.621987+00:00
-- url     : https://prove2.me/theorems/5c4e3758-02c1-5a4a-a033-cdf6aec6ec2a
-- title:
--   Global Theory: family Second Complement Inputs of tu Size of d Gam Size
-- statement:
--   The Global Theory construction uses the family Second Complement Inputs of tu Size of d Gam Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleComplementTwoAlongFamily.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleComplementTwoAlongFamily.lean#L18-L40

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamilyStatement
import Definitions.hex_ad.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeValuationSumEqLogGapFamilyStatement
import Definitions.hex_27.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamilyStatement
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement
import Definitions.hex_bb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimesLossLogSumAdmissibleStatement
import Definitions.hex_39.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleOffTypeFamilyBoundStatement
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamilyStatement
import Definitions.hex_dc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory

theorem GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm →
    Formalism.MainNotions.WeightDegreeSizes.FamilySecondComplementInputs Fm := by sorry
