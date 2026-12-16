-- Prove2me | Theorems.hex_b7.hex_71.Thm_GlobalTheory_ThK_ConeIntFac_mat_archRest
-- name    : GlobalTheory.ThK.ConeIntFac.mat_archRest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:53:18.404149+00:00
-- url     : https://prove2.me/theorems/b771f208-9c2f-5d41-9cbf-95eb1d388bc2
-- title:
--   Cone Int Fac: mat arch Rest
-- statement:
--   The Cone Int Fac construction uses the mat arch Rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerPairModelGoodDescent.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerPairModelGoodDescent.lean#L45-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegral
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_09.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerComponentAtPlaceMem
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerPairModelGoodDescent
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeIntFac
open GlobalTheory.TruncFix (truncU)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeIntFac.mat_archRest {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (k : UA σ J) :
    mat ((compArch σ J k)⁻¹ * k) = eInf F • (1 : Matrix (Fin n) (Fin n) (AE F E)) + (1 - eInf F) • mat k := by sorry
