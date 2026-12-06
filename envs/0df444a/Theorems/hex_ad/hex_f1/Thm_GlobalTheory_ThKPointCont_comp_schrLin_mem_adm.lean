-- Prove2me | Theorems.hex_ad.hex_f1.Thm_GlobalTheory_ThKPointCont_comp_schrLin_mem_adm
-- name    : GlobalTheory.ThKPointCont.comp_schrLin_mem_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:30:08.523327+00:00
-- url     : https://prove2.me/theorems/adf15938-10b2-5277-affa-bcbbdccf1c20
-- title:
--   Th KPoint Cont: comp schr Lin mem adm
-- statement:
--   The Th KPoint Cont construction uses the comp schr Lin mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseASecond.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseASecond.lean#L24-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_bc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPairConverse
import Definitions.hex_f1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClmThetaSumRhoPure
import Definitions.hex_4b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseASecond
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKPointCont

theorem GlobalTheory.ThKPointCont.comp_schrLin_mem_adm {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [Invertible (2 : AF F)]
    (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (w : (κ → AF F) × (κ → AF F)) :
    ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ schrLin ψ w ∈ (adeleClass F).adm κ := by sorry
