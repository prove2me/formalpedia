-- Prove2me | Theorems.hex_4a.hex_a3.Thm_GlobalTheory_cauchy_roots_bound
-- name    : GlobalTheory.cauchy_roots_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:23.902368+00:00
-- url     : https://prove2.me/theorems/4aa338db-d8c0-5a11-8cbd-035c7d612139
-- title:
--   Global Theory: cauchy roots bound
-- statement:
--   The Global Theory construction uses the cauchy roots bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeCardMulBoundOfEsymmNormLe.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootLeCardMulBoundOfEsymmNormLe.lean#L8-L17

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm
import Definitions.hex_83.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeCardMulBoundOfEsymmNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.cauchy_roots_bound : ∀ (n : ℕ) (B : Multiset ℂˣ) (M : ℝ), B.card = n → 1 ≤ M →
    (∀ j, 1 ≤ j → j ≤ n → ‖(B.map fun b : ℂˣ => (b : ℂ)).esymm j‖ ≤ M) →
    ∀ b ∈ B, ‖(b : ℂ)‖ ≤ n * M := by sorry
