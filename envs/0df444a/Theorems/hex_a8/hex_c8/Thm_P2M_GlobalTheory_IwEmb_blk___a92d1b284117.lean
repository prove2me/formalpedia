-- Prove2me | Theorems.hex_a8.hex_c8.Thm_P2M_GlobalTheory_IwEmb_blk___a92d1b284117
-- name    : P2M_GlobalTheory_IwEmb_blk___a92d1b284117
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:03.373332+00:00
-- url     : https://prove2.me/theorems/a8c88d0e-d0b0-57bf-b583-3e85c566b4a5
-- title:
--   P2 M Global Theory Iw Emb blk   a92d1b284117: P2 M Global Theory Iw Emb blk   a92d1b284117
-- statement:
--   The P2 M Global Theory Iw Emb blk   a92d1b284117 construction uses the P2 M Global Theory Iw Emb blk   a92d1b284117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L99-L101

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem
variable {A : Type} [CommRing A] {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A}
  {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}

theorem P2M_GlobalTheory_IwEmb_blk___a92d1b284117 (G : Matrix (Fin b) (Fin b) A) (t s : A) (z : Fin b → A) :
    blk G t s *ᵥ Sum.elim z 0 = Sum.elim (G *ᵥ z) 0 := by sorry

alias «GlobalTheory».«IwEmb».«blk_ι» := P2M_GlobalTheory_IwEmb_blk___a92d1b284117
