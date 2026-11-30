-- Prove2me | Theorems.hex_b8.hex_dc.Thm_Brocard_berndt_galway_chunk_2438
-- name    : Brocard.berndt_galway_chunk_2438
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T06:28:39.171026+00:00
-- url     : https://prove2.me/theorems/b8dc1bdb-20a8-4080-bf59-29526f6de555
-- title:
--   No solutions of $n!+1=m^2$ with $438309352 \le n < 438489208$ (Berndt-Galway search, chunk 2438 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$438309352 \le n < 438489208.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 2438 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 214 of 556 of block 4, `Brocard.berndt_galway_block_4`; group g053); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_4`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_2438 (n m : ℕ) (h1 : 438309352 ≤ n) (h2 : n < 438489208) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
