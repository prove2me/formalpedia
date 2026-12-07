-- Prove2me | Theorems.hex_90.hex_40.Thm_P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6
-- name    : P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:36.561118+00:00
-- url     : https://prove2.me/theorems/9040dde1-68a2-56b7-8e7b-489ab0380c2e
-- title:
--   P2 M Global Theory Th K Flag Semi Is Frame  x 756c661e56c6: P2 M Global Theory Th K Flag Semi Is Frame  x 756c661e56c6
-- statement:
--   The P2 M Global Theory Th K Flag Semi Is Frame  x 756c661e56c6 construction uses the P2 M Global Theory Th K Flag Semi Is Frame  x 756c661e56c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L237-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L237-L237

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
open GlobalTheory.LeviUnitary
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagSemi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n m : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin m) (Fin m) E} {H : Plane E n m}
  {π : Matrix (Fin m) (Fin n) E}

theorem P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6 (h : IsFrame σ J J₁ H π) : incM F π *ᵥ incV F H.x = 0 := by sorry

alias «GlobalTheory».«ThK».«FlagSemi».«IsFrame».«πx» := P2M_GlobalTheory_ThK_FlagSemi_IsFrame__x_756c661e56c6
