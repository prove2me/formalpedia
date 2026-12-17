-- Prove2me | Theorems.hex_bc.hex_c8.Thm_Sublemma_OEIS_oeis_a229075
-- name    : Sublemma.OEIS.oeis_a229075
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:24.621976+00:00
-- url     : https://prove2.me/theorems/bcc8b36f-cadd-5924-94d3-8f9611c48bb7
-- title:
--   A229075: the constant `21` in `p^2 + q^2 + c`
-- statement:
--   # A229075: the constant `21` in `p^2 + q^2 + c`
--
--   Source: https://oeis.org/A229075
--   Credit: @trnorga
--
--   A229075 lists the primes of the form `p^2 + q^2 + 21` with `p` and `q` consecutive primes. The OEIS
--   entry states:
--
--     Conjecture: the expression `p^2 + q^2 + c` with `p` and `q` consecutive primes and `c = 21`
--     generates more primes than any other value of `c` in the range `1..150`.
--
--   Conventions. `count c` is the number of indices `i < 5000` such that
--   `Nat.nth Nat.Prime i ^ 2 + Nat.nth Nat.Prime (i + 1) ^ 2 + c` is prime, i.e. `p` runs over the first
--   5000 primes `2, ..., 48611` and `q` is the next prime; 5000 is the range of the entry's own b-file
--   (Table of n, a(n) for n = 1..5000). `c` ranges over the integers `1, ..., 150` inclusive, and
--   `generates more primes` is stated as a strict inequality.
-- source:
--   https://oeis.org/A229075

import Mathlib
import Definitions.hex_71.hex_89.Def_Sublemma_Rem_oeis_A229075

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a229075 : ∀ c : ℕ, 1 ≤ c → c ≤ 150 → c ≠ 21 → count c < count 21 := by sorry
end Sublemma.OEIS
