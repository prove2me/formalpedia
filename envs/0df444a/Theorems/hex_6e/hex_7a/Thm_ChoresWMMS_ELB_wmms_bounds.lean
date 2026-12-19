-- Prove2me | Theorems.hex_6e.hex_7a.Thm_ChoresWMMS_ELB_wmms_bounds
-- name    : ChoresWMMS.ELB.wmms_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:50:11.257907+00:00
-- url     : https://prove2.me/theorems/6e7aea84-1acc-5961-b34f-72c86ccde482
-- title:
--   WMMS bounds in $I_{t,K}$: $\mathrm{WMMS}_{\mathrm{root}}\le t/q$, $\mathrm{WMMS}_a\le 1/(q2^a)$
-- statement:
--   This is Lemma 5.5 (WMMS bounds) of Nguyen, Elbassioni and Rothe for their lower-bound family $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`). Small WMMS benchmarks force agents to receive only cheap chores, which drives the lower bound $e$ on the universal WMMS approximation factor.
--
--   Let $t\ge4$ and $K\ge1$ be integers, $g=1+\frac1t$ and $q=g^{t-3}$. In the instance $I_{t,K}$ (groups $G_0,\dots,G_{K-1}$ with $|G_a|=2^a$, root weight $t$, weights $g^{a-1}/2^a$ in group $a\ge1$, costs $1/2^{\max(a,b)}$):
--
--   1. the root agent satisfies
--   $$
--   \mathrm{WMMS}_{\mathrm{root}}\le\frac tq;
--   $$
--   2. every agent of group $a\ge1$ satisfies
--   $$
--   \mathrm{WMMS}_a\le\frac1{q\,2^a}.
--   $$
--
--   These bounds come from explicit integral packings of each agent's scaled costs into bins whose capacities are the agents' weights. The total weight of groups $0,\dots,\ell$ is $t\,g^\ell$, and the geometric capacity inequality $q(\ell+3)\le t\,g^\ell$ shows that it always exceeds the load to be packed plus the integrality reserve.
--
--   **Formalization Note** Groups are indexed from $0$ (the paper's $G_{a+1}$ is our group $a$). The packing is produced by the platform lemmas `ChoresWMMS.e_lb_staged_packing` and `ChoresWMMS.e_lb_geometric_capacity`.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.2, Lemma 5.5 (WMMS bounds), eq. (29), p. 13.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem wmms_bounds (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (x : Node K) :
    WMMS (inst t K) x ≤
      if (x.1 : ℕ) = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ (x.1 : ℕ)) := by sorry

end ChoresWMMS.ELB
