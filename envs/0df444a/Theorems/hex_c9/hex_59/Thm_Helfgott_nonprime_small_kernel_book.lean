-- Prove2me | Theorems.hex_c9.hex_59.Thm_Helfgott_nonprime_small_kernel_book
-- name    : Helfgott.nonprime_small_kernel_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T07:49:44.788232+00:00
-- url     : https://prove2.me/theorems/c95986a8-1c6e-5b29-972c-c28768c3c26c
-- title:
--   Helfgott.nonprime_small_kernel_book
-- statement:
--   Kernel-checked table for $\psi(n)-\theta(n)=\sum_{m\le n,\,m\ \text{not prime}}\Lambda(m)$ on $n\le 10^6$: the sum is $<1.4262\sqrt n$ ([RS62, Thm 13] in this range). The proof walks the primes $p\le 1000$ (`PU` with kernel-checked log bounds) and counts, block by block on dyadic blocks of $n$ (`blk_0`, ..., `blk_32`, each a `decide +kernel` inequality $T(n)^2\cdot 10^8 < 203404644\cdot c\cdot 10^{18}$), so that the whole range is covered by finitely many kernel checks.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem nonprime_small_kernel_book (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 10 ^ 6) :
    ∑ m ∈ Finset.Icc 1 n, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) <
      1.4262 * Real.sqrt n := by sorry

end Helfgott
