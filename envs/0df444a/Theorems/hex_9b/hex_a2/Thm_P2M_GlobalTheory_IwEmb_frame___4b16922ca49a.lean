-- Prove2me | Theorems.hex_9b.hex_a2.Thm_P2M_GlobalTheory_IwEmb_frame___4b16922ca49a
-- name    : P2M_GlobalTheory_IwEmb_frame___4b16922ca49a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:44.84347+00:00
-- url     : https://prove2.me/theorems/9ba29a17-454f-55b4-9a1d-a0727fc517e5
-- title:
--   P2 M Global Theory Iw Emb frame   4b16922ca49a: P2 M Global Theory Iw Emb frame   4b16922ca49a
-- statement:
--   The P2 M Global Theory Iw Emb frame   4b16922ca49a construction uses the P2 M Global Theory Iw Emb frame   4b16922ca49a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L83-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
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

theorem P2M_GlobalTheory_IwEmb_frame___4b16922ca49a (z : Fin b → A) : frame x y ι *ᵥ Sum.elim z 0 = ι *ᵥ z := by sorry

alias «GlobalTheory».«IwEmb».«frame_ι» := P2M_GlobalTheory_IwEmb_frame___4b16922ca49a
