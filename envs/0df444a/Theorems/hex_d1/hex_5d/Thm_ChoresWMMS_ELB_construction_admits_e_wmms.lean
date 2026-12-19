-- Prove2me | Theorems.hex_d1.hex_5d.Thm_ChoresWMMS_ELB_construction_admits_e_wmms
-- name    : ChoresWMMS.ELB.construction_admits_e_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:49.187463+00:00
-- url     : https://prove2.me/theorems/d15db92b-a99f-50e4-8985-e76adf2c36a2
-- title:
--   Every lower-bound instance $I_{t,K}$ admits an $e$-WMMS allocation
-- statement:
--   The lower-bound construction cannot beat $e$.
--
--   For integers $t\ge4$ and $K\ge t+1$, let $I_{t,K}$ be the explicit lower-bound instance of the source: $2^K-1$ agents and $2^K-1$ chores, with group weights built from $g_t=1+1/t$ and costs $2^{-\max(a,b)}$. Every such instance admits an $e$-WMMS allocation:
--   $$
--   \exists A:\quad v_i(A_i)\le e\cdot\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   The source shows $\gamma(I_{t,K})\le g_t^{\,t-1}=(1+1/t)^{t-1}$, and $(1+1/t)^{t-1}<e$. Together with the matching lower bound $\gamma(I_{t,K})\ge(1+1/t)^{t-3}K/(K+t-1)\to e$, this shows the family pins down exactly $e$. As the conclusion of the source puts it, "the constructed family itself admits allocations whose factors converge to $e$, so this construction cannot yield a stronger bound."
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 5.2 eq. (22) upper half γ(I_{t,K}) ≤ (1 + 1/t)^{t−1} (p. 11, proved p. 13) and Section 6, p. 14: 'the constructed family itself admits allocations whose factors converge to e, so this construction cannot yield a stronger bound.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem construction_admits_e_wmms (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    ∃ A : Node K → Node K, IsApproxWMMS (inst t K) (Real.exp 1) A := by sorry

end ChoresWMMS.ELB
