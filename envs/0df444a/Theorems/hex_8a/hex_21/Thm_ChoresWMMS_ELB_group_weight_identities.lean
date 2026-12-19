-- Prove2me | Theorems.hex_8a.hex_21.Thm_ChoresWMMS_ELB_group_weight_identities
-- name    : ChoresWMMS.ELB.group_weight_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:01:19.910402+00:00
-- url     : https://prove2.me/theorems/8a21d2d7-1b1d-5837-b453-e2bddd2942b9
-- title:
--   Lower-bound family: first $j$ groups have weight $t g^{j-1}$ and $2^j-1$ agents
-- statement:
--   The cumulative weights of the lower-bound family are geometric (eq. (25)).
--
--   In the instance $I_{t,K}$ ($t\ge1$), group $G_a$ ($0\le a<K$, 0-indexed) has $n_a=2^a$ agents. The root agent has weight $t$, and each agent of group $a\ge1$ has weight $g^{a-1}/2^a$, where $g=1+1/t$. For every $1\le j\le K$, the agents of the first $j$ groups satisfy
--   $$
--   \sum_{a<j}\ \sum_{x\in G_a} w_x\;=\;t\,g^{\,j-1},\qquad \bigl|\,G_0\cup\dots\cup G_{j-1}\bigr|=2^{j}-1 .
--   $$
--
--   These are the identities $R_{j-1}=\sum_{a<j}W_a=t\,g^{\,j-2}$ and $\sum_{a<j}n_a=n_j-1$ of eq. (25) in the source, which uses 1-indexed groups. In particular, the total weight is $t\,g^{K-1}$. They give the bin capacities used in the WMMS upper and lower bounds (Lemmas 5.5 and 5.6).
--
--   **Formalization Note** Groups are 0-indexed, so the source's $R_{j-1}=t g^{j-2}$ (groups $1,\dots,j-1$) appears here as $t g^{j-1}$ for the first $j$ groups.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.1, p. 12, eq. (24) w_1 = t, w_i = g^{i−2}/n_i, and eq. (25) W_1 = t, W_i = g^{i−2}, R_{j−1} := Σ_{a<j} W_a = t g^{j−2}, Σ_{a<j} n_a = n_j − 1; 'Total weight is t g^{K−1}'.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem group_weight_identities (t : ℕ) (ht : 1 ≤ t) (K : ℕ) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    ∑ x ∈ univ.filter (fun x : Node K => (x.1 : ℕ) < j), weight t x = t * g t ^ (j - 1) ∧
      (univ.filter (fun x : Node K => (x.1 : ℕ) < j)).card = 2 ^ j - 1 := by sorry

end ChoresWMMS.ELB
