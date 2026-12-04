-- Prove2me | Theorems.hex_4e.hex_e9.Thm_GlobalTheory_InertUnitNorm_algebraMap_mem_maximalIdeal_iff
-- name    : GlobalTheory.InertUnitNorm.algebraMap_mem_maximalIdeal_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:33:48.512545+00:00
-- url     : https://prove2.me/theorems/4ee90baf-23c0-524b-9f5b-0673dc73a2d2
-- title:
--   Inert Unit Norm: algebra Map mem maximal Ideal iff
-- statement:
--   The Inert Unit Norm construction uses the algebra Map mem maximal Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L193-L198

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.InertUnitNorm
open IsDedekindDomain.HeightOneSpectrum Polynomial

theorem GlobalTheory.InertUnitNorm.algebraMap_mem_maximalIdeal_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (e : 𝓞 F) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) e ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      e ∈ v.asIdeal := by sorry
