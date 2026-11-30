-- Prove2me | Theorems.hex_d3.hex_02.Thm_GlobalTheory_ElementarySymmetricNormBound_norm_unit_le_of_esymm
-- name    : GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:59:46.223183+00:00
-- url     : https://prove2.me/theorems/d302ab14-f2de-54d7-9622-45e8b5e68d2b
-- title:
--   Elementary Symmetric Norm Bound: norm unit le of esymm
-- statement:
--   The Elementary Symmetric Norm Bound construction uses the norm unit le of esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L58-L68

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ElementarySymmetricNormBound
open Polynomial

theorem GlobalTheory.ElementarySymmetricNormBound.norm_unit_le_of_esymm :
    ∀ (n : ℕ) (B : Multiset ℂˣ) (M : ℝ), Multiset.card B = n → (1 : ℝ) ≤ M →
      (∀ (j : ℕ), (1 : ℕ) ≤ j → j ≤ n →
        ‖Multiset.esymm (Multiset.map (fun (b : ℂˣ) ↦ (↑b : ℂ)) B) j‖ ≤ M) →
      ∀ b ∈ B, ‖(↑b : ℂ)‖ ≤ (↑n : ℝ) * M := by sorry
