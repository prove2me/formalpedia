-- Prove2me | Theorems.hex_84.hex_9c.Thm_GlobalTheory_HTRho_finrank_homO_quot
-- name    : GlobalTheory.HTRho.finrank_homO_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:15:14.407938+00:00
-- url     : https://prove2.me/theorems/849ce38c-f5fe-5457-8524-415082a62959
-- title:
--   HTRho: finrank hom O quot
-- statement:
--   The HTRho construction uses the finrank hom O quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartDeformationDim.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRhoPartDeformationDim.lean#L72-L76

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMapEqOfKerEq
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructureStatement
import Definitions.hex_69.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFirstDeRhamHomologyHodgeFiltrationOfFieldStatement
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_d8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKsSubMapClsEqHomOStatement
import Definitions.hex_d8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTopStatement
import Definitions.hex_e3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerFormApplyStatement
import Definitions.hex_1d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEquivariantHomEqAugmentationQuotientStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApplyStatement
import Definitions.hex_7f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFinrankDeRhamQuotientCharacterStatement
import Definitions.hex_df.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartLieDeRhamQuotientStatement
import Definitions.hex_34.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomHarrisTaylorOrderMoritaStatement
import Definitions.hex_8f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRhoPartDeformationDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTRho
open Module GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
universe v
variable {k O C : Type*} {H : Type v} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.finrank_homO_quot {W V : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (σW : O →+* Module.End k W) (τ : O →+* Module.End k V)
    (χ : C →+* k) (hτ : ∀ c, τ (algebraMap C O c) = χ c • 1) :
    finrank k (homO σW τ) =
      finrank k (homO (qAct σW (mSub σW χ ⊤) (mSub_stable σW χ ⊤ (fun _ _ _ => trivial))) τ) := by sorry
