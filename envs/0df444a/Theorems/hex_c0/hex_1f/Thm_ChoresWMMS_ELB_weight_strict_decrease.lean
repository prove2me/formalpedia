-- Prove2me | Theorems.hex_c0.hex_1f.Thm_ChoresWMMS_ELB_weight_strict_decrease
-- name    : ChoresWMMS.ELB.weight_strict_decrease
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:02:42.221836+00:00
-- url     : https://prove2.me/theorems/c01f2d8b-1a21-5abb-9a8a-d58a5969f0f5
-- title:
--   Lower-bound family: individual weights strictly decrease across groups
-- statement:
--   In the lower-bound family, individual weights strictly decrease from group to group.
--
--   In the instance $I_{t,K}$ with $t\ge2$ and $g=1+1/t$, the root agent (group $0$) has weight $t$, and each agent of group $a\ge1$ has weight $g^{a-1}/2^a$. If agent $x$ belongs to an earlier group than agent $y$, then
--   $$
--   w_y<w_x .
--   $$
--
--   This is the source's remark "Individual weights decrease strictly: $w_2=1/2<t$ and $w_{i+1}/w_i=g/2<1$" (Section 5.1). It is used whenever a chore that does not fit into a bin of some group cannot fit into any bin of a later group either (Lemmas 5.5 and 5.6).
--
--   **Formalization Note** Groups are 0-indexed. The source fixes $t\ge4$; the statement only needs $t\ge2$, so that $g<2$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.1, p. 12, after eq. (25): 'Individual weights decrease strictly: w_2 = 1/2 < t and w_{i+1}/w_i = g/2 < 1.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem weight_strict_decrease (t : ℕ) (ht : 2 ≤ t) (K : ℕ) (x y : Node K) (hxy : (x.1 : ℕ) < (y.1 : ℕ)) :
    weight t y < weight t x := by sorry

end ChoresWMMS.ELB
