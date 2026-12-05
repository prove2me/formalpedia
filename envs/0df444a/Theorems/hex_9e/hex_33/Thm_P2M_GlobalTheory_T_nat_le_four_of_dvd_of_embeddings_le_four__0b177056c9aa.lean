-- Prove2me | Theorems.hex_9e.hex_33.Thm_P2M_GlobalTheory_T_nat_le_four_of_dvd_of_embeddings_le_four__0b177056c9aa
-- name    : P2M_GlobalTheory_T_nat_le_four_of_dvd_of_embeddings_le_four__0b177056c9aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:17.250892+00:00
-- url     : https://prove2.me/theorems/9e33d76c-5dd3-58e9-bda5-54c5e0d3aa38
-- title:
--   P2 M Global Theory T nat le four of dvd of embeddings le four  0b177056c9aa: P2 M Global Theory T nat le four of dvd of embeddings le four  0b177056c9aa
-- statement:
--   The P2 M Global Theory T nat le four of dvd of embeddings le four  0b177056c9aa construction uses the P2 M Global Theory T nat le four of dvd of embeddings le four  0b177056c9aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatLeFourOfDvdOfEmbeddingsLeFourStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatLeFourOfDvdOfEmbeddingsLeFourStatement.lean#L10-L12

import Mathlib
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFour
import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_7b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFourStatement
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
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_nat_le_four_of_dvd_of_embeddings_le_four__0b177056c9aa : ∀ (F : Type) [Field F] [NumberField F] (y : F) (m : ℕ) (r : 𝓞 F), y ≠ 0 → y = m * r →
    (∀ φ : F →+* ℂ, ‖φ y‖ ≤ 4) → m ≤ 4 := by sorry

alias «GlobalTheory».«T».«nat_le_four_of_dvd_of_embeddings_le_four'» := P2M_GlobalTheory_T_nat_le_four_of_dvd_of_embeddings_le_four__0b177056c9aa
