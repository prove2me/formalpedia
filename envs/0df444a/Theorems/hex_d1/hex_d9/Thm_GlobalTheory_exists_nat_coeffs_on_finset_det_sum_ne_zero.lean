-- Prove2me | Theorems.hex_d1.hex_d9.Thm_GlobalTheory_exists_nat_coeffs_on_finset_det_sum_ne_zero
-- name    : GlobalTheory.exists_nat_coeffs_on_finset_det_sum_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:50.813237+00:00
-- url     : https://prove2.me/theorems/d1d9b7f3-7084-46ff-b3d7-7d36cd5fe9f4
-- title:
--   Global Theory: exists nat coeffs on finset det sum ne zero
-- statement:
--   The Global Theory construction uses the exists nat coeffs on finset det sum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNatCoeffsDetSumSmulNeZero.lean#L36-L71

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

theorem GlobalTheory.exists_nat_coeffs_on_finset_det_sum_ne_zero {K : Type} [Field K] [CharZero K] {m n : ℕ}
    (T : Fin n → Matrix (Fin m) (Fin m) K) (s : Finset (Fin n)) :
    ∀ b : Fin n → K, (∑ i, b i • T i).det ≠ 0 →
      ∃ b' : Fin n → K, (∑ i, b' i • T i).det ≠ 0 ∧ ∀ i ∈ s, ∃ k : ℕ, b' i = k := by sorry
