-- Prove2me | Theorems.hex_69.hex_8d.Thm_Brocard_berndt_galway_chunk_1882
-- name    : Brocard.berndt_galway_chunk_1882
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T04:41:58.737604+00:00
-- url     : https://prove2.me/theorems/698d8df8-ff07-412b-85ee-fe973335bbfa
-- title:
--   No solutions of $n!+1=m^2$ with $338309352 \le n < 338489208$ (Berndt-Galway search, chunk 1882 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$338309352 \le n < 338489208.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 1882 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 214 of 556 of block 3, `Brocard.berndt_galway_block_3`; group g041); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_3`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_1882 (n m : ℕ) (h1 : 338309352 ≤ n) (h2 : n < 338489208) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
