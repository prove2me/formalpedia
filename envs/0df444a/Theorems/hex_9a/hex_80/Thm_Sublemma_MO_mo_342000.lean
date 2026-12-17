-- Prove2me | Theorems.hex_9a.hex_80.Thm_Sublemma_MO_mo_342000
-- name    : Sublemma.MO.mo_342000
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:40.006526+00:00
-- url     : https://prove2.me/theorems/9a80bb1c-7a0b-59b3-adc3-e5743ad83cca
-- title:
--   Sums of two squares that are prime: finite verification of observations 1 and 2
-- statement:
--   # Sums of two squares that are prime: finite verification of observations 1 and 2
--   The question lists observations (unproved) about numbers `a^2 + b^2` being prime:
--   (1) every odd positive integer `n` can be written `n = a + b` with `a, b` positive
--   and `a^2 + b^2` prime; (2) for every positive integer `a` there is a positive `b`
--   with `a^2 + b^2` prime. This file formalizes a finite check of these two
--   observations: (1) for every odd `n` with `3 ≤ n < 100` (for `n = 1` no positive split
--   exists) and (2) for every `a` with `1 ≤ a ≤ 50`. Observation 3 and the full statements
--   are not formalized.
--
--   Source: https://mathoverflow.net/questions/342000
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/342000

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_342000 :
    (∀ n : ℕ, 3 ≤ n → n < 100 → Odd n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ (a ^ 2 + b ^ 2).Prime) ∧
    (∀ a : ℕ, 0 < a → a ≤ 50 → ∃ b : ℕ, 0 < b ∧ (a ^ 2 + b ^ 2).Prime) := by sorry
end Sublemma.MO
