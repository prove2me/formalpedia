-- Prove2me | Theorems.hex_49.hex_e3.Thm_GlobalTheory_nat_le_four_of_dvd_of_embeddings_le_four
-- name    : GlobalTheory.nat_le_four_of_dvd_of_embeddings_le_four
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:48:22.400098+00:00
-- url     : https://prove2.me/theorems/49e368b7-605e-5bdb-a2d6-f8e01d4cc0ed
-- title:
--   Global Theory: nat le four of dvd of embeddings le four
-- statement:
--   The Global Theory construction uses the nat le four of dvd of embeddings le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatLeFourOfDvdOfEmbeddingsLeFour.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatLeFourOfDvdOfEmbeddingsLeFour.lean#L10-L40

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFour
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
open GlobalTheory

theorem GlobalTheory.nat_le_four_of_dvd_of_embeddings_le_four :
    ∀ (F : Type) [Field F] [NumberField F] (y : F) (m : ℕ) (r : 𝓞 F), y ≠ 0 → y = m * r →
    (∀ φ : F →+* ℂ, ‖φ y‖ ≤ 4) → m ≤ 4 := by sorry
