-- Prove2me | Theorems.hex_ac.hex_55.Thm_Brocard_berndt_galway_chunk_3984
-- name    : Brocard.berndt_galway_chunk_3984
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T11:03:05.809728+00:00
-- url     : https://prove2.me/theorems/ac5527d9-817c-48a8-85cb-7dc61181d823
-- title:
--   No solutions of $n!+1=m^2$ with $716366906 \le n < 716546762$ (Berndt-Galway search, chunk 3984 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$716366906 \le n < 716546762.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 3984 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 92 of 556 of block 7, `Brocard.berndt_galway_block_7`; group g086); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_7`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_3984 (n m : ℕ) (h1 : 716366906 ≤ n) (h2 : n < 716546762) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
