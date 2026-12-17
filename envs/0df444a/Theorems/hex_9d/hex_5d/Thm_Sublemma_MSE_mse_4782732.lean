-- Prove2me | Theorems.hex_9d.hex_5d.Thm_Sublemma_MSE_mse_4782732
-- name    : Sublemma.MSE.mse_4782732
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.153622+00:00
-- url     : https://prove2.me/theorems/9d5d7440-ab48-5f7b-b0a8-a2f50a505383
-- title:
--   Weak Goldbach for odd integers up to 99
-- statement:
--   # Weak Goldbach for odd integers up to 99
--
--   Source: https://math.stackexchange.com/questions/4782732
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   This finite portion of the weak Goldbach assertion covers every odd
--   integer from 7 through 99. The representations in this interval
--   can all use 3 as one of the three prime summands.
-- source:
--   https://math.stackexchange.com/questions/4782732

import Mathlib

set_option autoImplicit false

namespace Sublemma.MSE
theorem mse_4782732 : ∀ (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 99) (hn : n % 2 = 1),
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 3 + p + q := by sorry
end Sublemma.MSE
