-- Prove2me | Theorems.hex_da.hex_4d.Thm_Brocard_berndt_galway_group_108
-- name    : Brocard.berndt_galway_group_108
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T14:17:27.342451+00:00
-- url     : https://prove2.me/theorems/da4d37c7-3329-4fff-8c41-875bd33dee3c
-- title:
--   No solutions of $n!+1=m^2$ with $891726618 \le n < 900000000$ (Berndt-Galway search, group 108 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$891726618 \le n < 900000000.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 108 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 12 of 12 of block 8, `Brocard.berndt_galway_block_8`); it is proved from its 46 consecutive chunks (chunks 4959 to 5004 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_8`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_108 (n m : ℕ) (h1 : 891726618 ≤ n) (h2 : n < 900000000) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
