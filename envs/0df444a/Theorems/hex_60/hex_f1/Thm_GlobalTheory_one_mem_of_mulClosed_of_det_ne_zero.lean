-- Prove2me | Theorems.hex_60.hex_f1.Thm_GlobalTheory_one_mem_of_mulClosed_of_det_ne_zero
-- name    : GlobalTheory.one_mem_of_mulClosed_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:04.255391+00:00
-- url     : https://prove2.me/theorems/60f1a7d3-2540-584f-89bc-54d8690a5cc3
-- title:
--   Global Theory: one mem of mul Closed of det ne zero
-- statement:
--   The Global Theory construction uses the one mem of mul Closed of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemOfMulClosedOfDetNeZero.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemOfMulClosedOfDetNeZero.lean#L7-L50

import Mathlib
import Definitions.hex_a3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Polynomial
open GlobalTheory

theorem GlobalTheory.one_mem_of_mulClosed_of_det_ne_zero : ∀ {F K : Type} [Field F] [Field K] [Algebra F K]
    [Algebra.IsIntegral F K] {m : ℕ} (S : Submodule F (Matrix (Fin m) (Fin m) K)),
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → ∀ T ∈ S, T.det ≠ 0 → (1 : Matrix (Fin m) (Fin m) K) ∈ S := by sorry
