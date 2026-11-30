-- Prove2me | Theorems.hex_56.hex_7b.Thm_GlobalTheory_exists_nat_coeffs_det_ne_zero
-- name    : GlobalTheory.exists_nat_coeffs_det_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:58.965982+00:00
-- url     : https://prove2.me/theorems/567b46df-57e2-48b5-80c6-35fe4e8aa20b
-- title:
--   Global Theory: exists nat coeffs det ne zero
-- statement:
--   The Global Theory construction uses the exists nat coeffs det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L73-L80

import Mathlib
import Definitions.hex_fd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZero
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

theorem GlobalTheory.exists_nat_coeffs_det_ne_zero : ∀ {K : Type} [Field K] [CharZero K] {m n : ℕ}
    (T : Fin n → Matrix (Fin m) (Fin m) K) (b : Fin n → K),
    (∑ i, b i • T i).det ≠ 0 → ∃ a : Fin n → ℕ, (∑ i, (a i : K) • T i).det ≠ 0 := by sorry
