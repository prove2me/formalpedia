-- Prove2me | Theorems.hex_8d.hex_34.Thm_GlobalTheory_CTLawRat_inv_mul_mul_mem_unip_of_stabilizes
-- name    : GlobalTheory.CTLawRat.inv_mul_mul_mem_unip_of_stabilizes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:33:42.38115+00:00
-- url     : https://prove2.me/theorems/8d3422d1-3fc0-568b-a344-6c33e71626d0
-- title:
--   CTLaw Rat: inv mul mul mem unip of stabilizes
-- statement:
--   The CTLaw Rat construction uses the inv mul mul mem unip of stabilizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatIsLevi.lean#L167-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatIsLevi.lean#L167-L186

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_2a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatIsLevi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CTLawRat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CTLawRat.inv_mul_mul_mem_unip_of_stabilizes {d d₁ : ℕ} {W : Spc F E d} {H : Plane E d d₁} (s u : UA σ W.J) (t : (AE F E)ˣ)
    (hx : mat s *ᵥ incV F H.x = t.1 • incV F H.x)
    (hι : ∀ z, ∃ z', mat s *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z')
    (hu : u ∈ unip σ W H) : s⁻¹ * u * s ∈ unip σ W H := by sorry
