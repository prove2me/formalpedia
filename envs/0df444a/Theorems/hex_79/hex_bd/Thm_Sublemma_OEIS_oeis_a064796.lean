-- Prove2me | Theorems.hex_79.hex_bd.Thm_Sublemma_OEIS_oeis_a064796
-- name    : Sublemma.OEIS.oeis_a064796
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:10.76548+00:00
-- url     : https://prove2.me/theorems/79bd3fdb-ac3b-564e-8aec-84f6c6e24c3e
-- title:
--   OEIS A064796: the min-max of adjacent products around a circular permutation
-- statement:
--   # OEIS A064796: the min-max of adjacent products around a circular permutation
--
--   Source: https://oeis.org/A064796
--   Credit: @sntntHb
--
--   A064796: largest integer `m` such that every permutation `(p_1, ..., p_n)` of `(1, ..., n)`
--   satisfies `p_i * p_{i+1} >= m` for some `i`, `1 <= i <= n`, where `p_{n+1} = p_1`
--   (offset 1: 1, 2, 6, 8, 12, 15, 20, 24, 30, ...).
--
--   Conjecture (Jud McCranie, Oct 25 2001): `a(n) = (n+1)*(n+3)/4` for odd `n`, `a(n) = n*(n+4)/4`
--   for even `n`.
--
--   Formalized: a permutation of `(1, ..., n)` is `σ : Equiv.Perm (Fin n)` with `p_i = σ i + 1`, and
--   the cyclic successor of position `i` is `finRotate n i`. `main` states that the formula is the
--   greatest element of the set of such `m`, for every `n >= 3` (for `n = 1, 2` the formula gives
--   2 and 3, while the sequence starts 1, 2).
-- source:
--   https://oeis.org/A064796

import Mathlib
import Definitions.hex_44.hex_c0.Def_Sublemma_Rem_oeis_a064796

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a064796 : ∀ n : ℕ, 3 ≤ n →
    IsGreatest {m : ℕ | ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n,
      m ≤ ((σ i : ℕ) + 1) * ((σ (finRotate n i) : ℕ) + 1)} (f n) := by sorry
end Sublemma.OEIS
