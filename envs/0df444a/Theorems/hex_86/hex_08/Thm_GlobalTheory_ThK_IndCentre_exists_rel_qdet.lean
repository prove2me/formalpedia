-- Prove2me | Theorems.hex_86.hex_08.Thm_GlobalTheory_ThK_IndCentre_exists_rel_qdet
-- name    : GlobalTheory.ThK.IndCentre.exists_rel_qdet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:51.737472+00:00
-- url     : https://prove2.me/theorems/8608ddb2-1334-5146-9b47-45403040630c
-- title:
--   Ind Centre: exists rel qdet
-- statement:
--   The Ind Centre construction uses the exists rel qdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L31-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L31-L102

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Definitions.hex_9d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegral
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentityStatement
import Definitions.hex_9e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviActionFormula
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f8.hex_79.Thm_GlobalTheory_LeviHC_MidBlock_blk_castAdd_lt
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map
import Theorems.hex_de.hex_13.Thm_GlobalTheory_LeviHC_MidBlock_qdet_one
import Theorems.hex_b1.hex_1d.Thm_GlobalTheory_LeviHC_MidBlock_upperSpan_maps
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_StabLine_mem_stab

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
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IndCentre
open GlobalTheory.SmoothForms (gelfA)
open Formalism.REAL (GlRel qdet)
open GlobalTheory.LeviHC.MidBlock (stab mem_stab qdet_map qdet_one upperSpan_maps blk_castAdd_lt)

theorem GlobalTheory.ThK.IndCentre.exists_rel_qdet {M M₁ : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M₁] [Module ℂ M₁] {n₁ : ℕ}
    (X : Fin (1 + n₁ + 1) → Fin (1 + n₁ + 1) → Module.End ℂ M) (hX : GlRel X)
    (X₁ : Fin n₁ → Fin n₁ → Module.End ℂ M₁) (M' : Submodule ℂ M) (Γ : Submodule ℂ (M × M₁))
    (hΓ : ∀ f φ, (f, φ) ∈ Γ → f ∈ M') (hM : ∀ a b, ∀ x ∈ M', X a b x ∈ M')
    (hup : ∀ a b, blk n₁ a < blk n₁ b → ∀ x ∈ M', (X a b x, (0 : M₁)) ∈ Γ)
    (hmid : ∀ a b f φ, (f, φ) ∈ Γ → (X (mid a) (mid b) f, X₁ a b φ) ∈ Γ) (lx ly : ℂ)
    (hx : ∀ f φ, (f, φ) ∈ Γ →
      (X (Fin.castAdd 1 (Fin.castAdd n₁ 0)) (Fin.castAdd 1 (Fin.castAdd n₁ 0)) f, lx • φ) ∈ Γ)
    (hy : ∀ f φ, (f, φ) ∈ Γ → (X (Fin.natAdd (1 + n₁) 0) (Fin.natAdd (1 + n₁) 0) f, ly • φ) ∈ Γ) :
    ∀ a ∈ Algebra.adjoin ℂ (Set.range (qdet X)), ∃ b ∈ Algebra.adjoin ℂ (Set.range (qdet X₁)),
      ∀ f φ, (f, φ) ∈ Γ → (a f, b φ) ∈ Γ := by sorry
