-- Prove2me | Theorems.hex_64.hex_95.Thm_Sublemma_MO_mo_472150
-- name    : Sublemma.MO.mo_472150
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:51.04458+00:00
-- url     : https://prove2.me/theorems/6495070e-1b15-5b9e-b3e2-366671bb9421
-- title:
--   Divisor sums of the Jordan totient function
-- statement:
--   # Divisor sums of the Jordan totient function
--
--   Source: https://mathoverflow.net/questions/472150
--   Credit: @zarnab222-dev
--
--   The question builds lattices from number theoretic identities and states, for the Jordan
--   totient function `J_k`, the identity `sum over d dividing n of J_k(d) = n^k` (written in the
--   source with a typo as `J_k(n)` inside the sum; the summand is `J_k(d)`). This file states that
--   identity for every `k` and every positive integer `n`. Convention: `J_k(n)` is given by the
--   product formula `n^k * prod over primes p dividing n of (1 - 1/p^k)`, computed in the rationals.
-- source:
--   https://mathoverflow.net/questions/472150

import Mathlib
import Definitions.hex_38.hex_1f.Def_Sublemma_Rem_mo_472150

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_472150 : ∀ k n : ℕ, 0 < n → ∑ d ∈ n.divisors, jordan k d = (n : ℚ) ^ k := by sorry
end Sublemma.MO
