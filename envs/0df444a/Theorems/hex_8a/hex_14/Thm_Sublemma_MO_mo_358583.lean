-- Prove2me | Theorems.hex_8a.hex_14.Thm_Sublemma_MO_mo_358583
-- name    : Sublemma.MO.mo_358583
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:42.383864+00:00
-- url     : https://prove2.me/theorems/8a14560b-02f2-5b85-8548-4d1aa3a2f4ea
-- title:
--   Smallest solution of 24x = -1 (mod p)
-- statement:
--   # Smallest solution of 24x = -1 (mod p)
--
--   The question states that for primes p >= 5 the smallest x with 1 <= x <= p - 1
--   and 24x = -1 (mod p) is (p^2 - 1)/24 - p * floor(p/24). This file formalizes
--   exactly that stated special case (a = 24, b = -1): with natural-number
--   division and subtraction, `x := (p^2 - 1)/24 - p * (p/24)` satisfies
--   1 <= x <= p - 1, p divides 24x + 1, and no smaller y >= 1 has p dividing 24y + 1.
--   It does not address the general congruence a x = b (mod p).
--
--   Source: https://mathoverflow.net/questions/358583
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/358583

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_358583 : ∀ p : ℕ, p.Prime → 5 ≤ p →
    let x := (p ^ 2 - 1) / 24 - p * (p / 24)
    1 ≤ x ∧ x ≤ p - 1 ∧ p ∣ 24 * x + 1 ∧ ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24 * y + 1 := by sorry
end Sublemma.MO
