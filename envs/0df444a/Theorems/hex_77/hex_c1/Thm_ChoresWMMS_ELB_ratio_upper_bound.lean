-- Prove2me | Theorems.hex_77.hex_c1.Thm_ChoresWMMS_ELB_ratio_upper_bound
-- name    : ChoresWMMS.ELB.ratio_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:01:37.408487+00:00
-- url     : https://prove2.me/theorems/77c18c7f-028d-51ab-85e3-e234b4c56921
-- title:
--   $I_{t,K}$ admits a $(1+\frac1t)^{t-1}$-WMMS allocation (Thm 5.2, upper half of eq. (22))
-- statement:
--   This is the upper half of eq. (22) in Nguyen, Elbassioni and Rothe, Theorem 5.2: an explicit allocation of the lower-bound family $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`, groups indexed from $0$) is $\chi$-WMMS with $\chi=(1+\frac1t)^{t-1}$.
--
--   Let $t\ge4$ and $K\ge t+1$ be integers, and let $g=1+\frac1t$. In $I_{t,K}$ the agents and the chores are both indexed by nodes $(a,j)$, where $a<K$ is a group (block) and $j<2^a$. The cost of chore $(b,j')$ to an agent of group $a$ is $2^{-\max(a,b)}$. Then there is an allocation $A$ (a map from chores to agents) such that every agent $x$ satisfies
--   $$
--   c_x\big(A^{-1}(x)\big)\ \le\ g^{\,t-1}\cdot \mathrm{WMMS}_x .
--   $$
--
--   The allocation is the one in the paper. All chores of blocks $b<t$ go to the root agent $(0,0)$. A chore $(b,j)$ with $b\ge t$ goes to agent $\big(b-t+1,\ \lfloor j/2^{t-1}\rfloor\big)$, so each agent of group $a\ge1$ receives $2^{t-1}$ consecutive chores of block $a+t-1$. Together with the lower bound $\gamma(I_{t,K})\ge q=g^{t-3}$, this pins the optimal WMMS ratio of $I_{t,K}$ between $g^{t-3}$ and $g^{t-1}$.
--
--   **Formalization Note** `IsApproxWMMS I α A` says that every agent's cost for its bundle under $A$ is at most $\alpha$ times its WMMS value.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.3, Theorem 5.2 eq. (22) upper bound, via Lemma 5.6 and the allocation in its proof, p. 14.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem ratio_upper_bound (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    ∃ A : Node K → Node K, IsApproxWMMS (inst t K) (g t ^ (t - 1)) A := by sorry

end ChoresWMMS.ELB
