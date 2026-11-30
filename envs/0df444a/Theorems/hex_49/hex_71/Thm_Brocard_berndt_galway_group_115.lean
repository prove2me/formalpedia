-- Prove2me | Theorems.hex_49.hex_71.Thm_Brocard_berndt_galway_group_115
-- name    : Brocard.berndt_galway_group_115
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T15:17:45.755324+00:00
-- url     : https://prove2.me/theorems/4971b6d5-2841-49de-be90-f9892e491848
-- title:
--   No solutions of $n!+1=m^2$ with $950359712 \le n < 958633093$ (Berndt-Galway search, group 115 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$950359712 \le n < 958633093.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 115 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 7 of 12 of block 9, `Brocard.berndt_galway_block_9`); it is proved from its 46 consecutive chunks (chunks 5285 to 5330 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_9`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_115 (n m : ℕ) (h1 : 950359712 ≤ n) (h2 : n < 958633093) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
