-- Prove2me | Theorems.hex_53.hex_3a.Thm_P2M_GlobalTheory_ConjRelDbl_conj_schr__c5d5d8b9bea3
-- name    : P2M_GlobalTheory_ConjRelDbl_conj_schr__c5d5d8b9bea3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:35:37.505998+00:00
-- url     : https://prove2.me/theorems/533a2cdd-29d9-5f37-903b-e6414455abdb
-- title:
--   P2 M Global Theory Conj Rel Dbl conj schr  c5d5d8b9bea3: P2 M Global Theory Conj Rel Dbl conj schr  c5d5d8b9bea3
-- statement:
--   The P2 M Global Theory Conj Rel Dbl conj schr  c5d5d8b9bea3 construction uses the P2 M Global Theory Conj Rel Dbl conj schr  c5d5d8b9bea3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L67-L69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverseStatement
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
import Definitions.hex_39.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGaussian
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply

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
open GlobalTheory GlobalTheory.ConjRelDbl
open GlobalTheory.DblEval (conjLin conjLin_apply)
variable {R : Type} [CommRing R] [Invertible (2 : R)]
variable (ψ : AddChar R ℂ) (hψ : ∀ t, ‖ψ t‖ = 1)
include hψ

theorem P2M_GlobalTheory_ConjRelDbl_conj_schr__c5d5d8b9bea3 {κ : Type} [Fintype κ] (w : (κ → R) × (κ → R)) (φ : (κ → R) → ℂ) (x : κ → R) :
    starRingEnd ℂ (schr ψ w φ x) = schr ψ⁻¹ w (fun x => starRingEnd ℂ (φ x)) x := by sorry

alias «GlobalTheory».«ConjRelDbl».«conj_schr'» := P2M_GlobalTheory_ConjRelDbl_conj_schr__c5d5d8b9bea3
