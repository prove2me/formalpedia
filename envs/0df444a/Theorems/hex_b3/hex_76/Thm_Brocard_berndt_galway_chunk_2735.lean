-- Prove2me | Theorems.hex_b3.hex_76.Thm_Brocard_berndt_galway_chunk_2735
-- name    : Brocard.berndt_galway_chunk_2735
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T07:23:22.825548+00:00
-- url     : https://prove2.me/theorems/b376bf36-e407-4e71-984d-e3be7cdd2993
-- title:
--   No solutions of $n!+1=m^2$ with $491726618 \le n < 491906474$ (Berndt-Galway search, chunk 2735 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$491726618 \le n < 491906474.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 2735 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 511 of 556 of block 4, `Brocard.berndt_galway_block_4`; group g060); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_4`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_2735 (n m : ℕ) (h1 : 491726618 ≤ n) (h2 : n < 491906474) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
