-- Prove2me | Theorems.hex_c5.hex_4c.Thm_GlobalTheory_sq_dvd_choose_prime_pow
-- name    : GlobalTheory.sq_dvd_choose_prime_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:31.083702+00:00
-- url     : https://prove2.me/theorems/c54c1c6f-6e0f-4dd4-b5b0-39ea4cccaa40
-- title:
--   Global Theory: sq dvd choose prime pow
-- statement:
--   The Global Theory construction uses the sq dvd choose prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXPowPrimePowSubOneMemSpan.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneAddXPowPrimePowSubOneMemSpan.lean#L5-L27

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

theorem GlobalTheory.sq_dvd_choose_prime_pow (l : ℕ) (hl : l.Prime) (b k : ℕ) (hb : 1 ≤ b) (hk0 : k ≠ 0)
    (hk : k < l ^ (b - 1)) : l ^ 2 ∣ (l ^ b).choose k := by sorry
