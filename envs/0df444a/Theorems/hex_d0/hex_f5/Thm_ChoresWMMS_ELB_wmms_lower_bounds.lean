-- Prove2me | Theorems.hex_d0.hex_f5.Thm_ChoresWMMS_ELB_wmms_lower_bounds
-- name    : ChoresWMMS.ELB.wmms_lower_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:56:20.758573+00:00
-- url     : https://prove2.me/theorems/d0f5b413-faa0-5cb5-a129-ceff55c9ea68
-- title:
--   WMMS lower bounds in $I_{t,K}$: $\mu_{\mathrm{root}}\ge t/\chi$, $\mu_a\ge1/(\chi2^a)$ (Lemma 5.6)
-- statement:
--   This is Lemma 5.6 of Nguyen, Elbassioni and Rothe: lower bounds on the WMMS values in their lower-bound family $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`, groups indexed from $0$).
--
--   Let $t\ge4$ and $K\ge t+1$ be integers, $g=1+\frac1t$ and $\chi=g^{t-1}$. Let $x$ be an agent of group $a$ with $a+t\le K$; in the paper's 1-indexed groups this is $2\le i\le K-t+1$, together with the root. Then
--   $$
--   \mathrm{WMMS}_x\ \ge\ \begin{cases}\dfrac{t}{\chi}, & a=0\ \text{(the root agent)},\\[2mm] \dfrac{1}{\chi\,2^{a}}, & a\ge1 .\end{cases}
--   $$
--
--   Together with the upper bounds $\mathrm{WMMS}_x\le t/q$, resp. $1/(q2^a)$ with $q=g^{t-3}$, the WMMS values are pinned down up to the factor $g^2$. In the paper these lower bounds show that the explicit allocation that gives the first $t$ blocks to the root and block $a+t-1$ to group $a$ is $\chi$-WMMS. Hence $\gamma(I_{t,K})\le\chi=(1+\frac1t)^{t-1}$, the upper half of eq. (22).
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.3, Lemma 5.6 and its proof, p. 14.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem wmms_lower_bounds (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) (x : Node K)
    (hx : (x.1 : ℕ) + t ≤ K) :
    (if (x.1 : ℕ) = 0 then (t : ℝ) / g t ^ (t - 1) else 1 / (g t ^ (t - 1) * 2 ^ (x.1 : ℕ)))
      ≤ WMMS (inst t K) x := by sorry

end ChoresWMMS.ELB
