-- Prove2me | Theorems.hex_d5.hex_c7.Thm_GlobalTheory_InertUnitNorm_exists_int_sol
-- name    : GlobalTheory.InertUnitNorm.exists_int_sol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:33:16.500391+00:00
-- url     : https://prove2.me/theorems/d5c7584a-91af-500f-9e7e-42f8ab6c6579
-- title:
--   Inert Unit Norm: exists int sol
-- statement:
--   The Inert Unit Norm construction uses the exists int sol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L213-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitEqNormCompletionTensorOfIsInertAt.lean#L213-L274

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

theorem GlobalTheory.InertUnitNorm.exists_int_sol {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (b c : 𝓞 F) (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (hroot : ∀ r : 𝓞 F, r ^ 2 + b * r + c ∉ v.asIdeal)
    (U : v.adicCompletionIntegers F) (hU : Valued.v (U : v.adicCompletion F) = 1) :
    ∃ x y : v.adicCompletionIntegers F,
      x ^ 2 - algebraMap (𝓞 F) _ b * x * y + algebraMap (𝓞 F) _ c * y ^ 2 = U := by sorry
