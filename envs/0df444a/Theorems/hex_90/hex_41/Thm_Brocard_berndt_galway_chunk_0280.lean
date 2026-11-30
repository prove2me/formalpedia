-- Prove2me | Theorems.hex_90.hex_41.Thm_Brocard_berndt_galway_chunk_0280
-- name    : Brocard.berndt_galway_chunk_0280
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T18:40:40.338785+00:00
-- url     : https://prove2.me/theorems/9041a234-7e5e-4115-8cad-6d7291e49207
-- title:
--   No solutions of $n!+1=m^2$ with $50179860 \le n < 50359716$ (Berndt-Galway search, chunk 280 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$50179860 \le n < 50359716.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 280 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 280 of 556 of block 0, `Brocard.berndt_galway_block_0`; group g006); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_0`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_0280 (n m : ℕ) (h1 : 50179860 ≤ n) (h2 : n < 50359716) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
