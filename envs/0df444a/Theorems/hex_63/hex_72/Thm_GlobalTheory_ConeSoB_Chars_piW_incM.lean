-- Prove2me | Theorems.hex_63.hex_72.Thm_GlobalTheory_ConeSoB_Chars_piW_incM
-- name    : GlobalTheory.ConeSoB.Chars.piW_incM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:44.188004+00:00
-- url     : https://prove2.me/theorems/63725620-7774-5030-a357-f7e95100b393
-- title:
--   Chars: pi W inc M
-- statement:
--   The Chars construction uses the pi W inc M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleThirdForm.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleThirdForm.lean#L42-L43

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestExtra
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_9f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianSplitSymplecticPair
import Definitions.hex_3e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplit
import Definitions.hex_02.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleThirdForm
import Theorems.hex_ef.hex_ce.Thm_GlobalTheory_FourSumComposition_piW_incM
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB GlobalTheory.ConeSoB.Chars
open GlobalTheory.FlipMatch (pairM coX coY)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSoB.Chars.piW_incM {v : Pl F} (t : E →ₐ[F] Fv F v) {m n : Type} (A : Matrix m n E) :
    (incM F A).map (piW t) = A.map t := by sorry
