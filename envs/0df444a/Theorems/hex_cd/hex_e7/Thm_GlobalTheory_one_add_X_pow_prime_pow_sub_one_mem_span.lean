-- Prove2me | Theorems.hex_cd.hex_e7.Thm_GlobalTheory_one_add_X_pow_prime_pow_sub_one_mem_span
-- name    : GlobalTheory.one_add_X_pow_prime_pow_sub_one_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:08:10.345817+00:00
-- url     : https://prove2.me/theorems/cde7b5e7-4946-5aa1-afa6-c48b33301314
-- title:
--   Global Theory: one add X pow prime pow sub one mem span
-- statement:
--   The Global Theory construction uses the one add X pow prime pow sub one mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXPowPrimePowSubOneMemSpan.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXPowPrimePowSubOneMemSpan.lean#L29-L50

import Mathlib
import Definitions.hex_8b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXPowPrimePowSubOneMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.one_add_X_pow_prime_pow_sub_one_mem_span (l : ℕ) [Fact l.Prime] (b : ℕ) (hb : 1 ≤ b) :
    ((1 + Polynomial.X) ^ (l ^ b) - 1 : Polynomial ℤ) ∈
      Ideal.span {((l : Polynomial ℤ)) ^ 2, Polynomial.X ^ (l ^ (b - 1))} := by sorry
