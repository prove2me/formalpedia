-- Prove2me | Theorems.hex_71.hex_8b.Thm_GlobalTheory_ThK_SkewChain_skew_chain
-- name    : GlobalTheory.ThK.SkewChain.skew_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:33.312859+00:00
-- url     : https://prove2.me/theorems/718b7126-5251-55ad-b459-b9f43e9cc5bd
-- title:
--   Skew Chain: skew chain
-- statement:
--   The Skew Chain construction uses the skew chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewChain.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewChain.lean#L24-L39

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
import Definitions.hex_3d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewChain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SkewChain
open GlobalTheory.ThK.TowerInt

theorem GlobalTheory.ThK.SkewChain.skew_chain : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Y : Spc F E n) (W : Spc F E d)
    (Mo : Model σ Y W) (χX χW : Chr F E) (om : Rep σ Y W) (r s r' s' : ℕ), IsPair B Mo χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
    (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))) (p : ℕ), H'.IsAdapted σ B W (sp 0) i₀ i₁ →
    (∀ i < p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ i < p,
      ∃ (Z : Spc F E (d₁ - 2 * i)) (r₁ s₁ : ℕ), (GlobalTheory.ThK.TowerInt.reJ (sp i) Z).IsSkew σ B r₁ s₁ := by sorry
