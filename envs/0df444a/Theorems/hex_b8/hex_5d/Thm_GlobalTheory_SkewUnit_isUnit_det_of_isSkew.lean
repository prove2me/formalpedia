-- Prove2me | Theorems.hex_b8.hex_5d.Thm_GlobalTheory_SkewUnit_isUnit_det_of_isSkew
-- name    : GlobalTheory.SkewUnit.isUnit_det_of_isSkew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:24:34.532291+00:00
-- url     : https://prove2.me/theorems/b85ddc4f-4105-58bc-a150-4aeaf0902e8c
-- title:
--   Skew Unit: is Unit det of is Skew
-- statement:
--   The Skew Unit construction uses the is Unit det of is Skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetGramSkewHermitianSignature.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetGramSkewHermitianSignature.lean#L11-L14

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramSkewHermitianSignature
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SkewUnit

theorem GlobalTheory.SkewUnit.isUnit_det_of_isSkew : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d : ℕ) (W : Spc F E d) (r s : ℕ), W.IsSkew σ B r s → IsUnit W.J.det := by sorry
