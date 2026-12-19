-- Prove2me | Theorems.hex_d0.hex_17.Thm_ChoresWMMS_no_wmms_any_n
-- name    : ChoresWMMS.no_wmms_any_n
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:02.278475+00:00
-- url     : https://prove2.me/theorems/d017fe3a-20cf-5ec5-a26c-1f1c78356ba7
-- title:
--   For every $n\ge2$: an $n$-agent instance with no allocation better than $\frac{\sqrt3+1}2$-WMMS (so no WMMS allocation)
-- statement:
--   This is the consequence of Theorem 5 discussed in the introduction (p. 3) and in Section 5.2 (p. 17).
--
--   For every number of agents $n\ge2$ there is an instance with exactly $n$ agents that satisfies:
--
--   - positive weights summing to $1$, listed in non-increasing order;
--   - nonnegative additive costs;
--   - no allocation is better than $\frac{\sqrt3+1}{2}$-WMMS: no allocation $A$ satisfies $v_i(A_i)\le\beta\,\mathrm{WMMS}_i$ for all $i$ with $\beta<\frac{\sqrt3+1}2\approx1.366$.
--
--   In particular, there is no WMMS allocation ($\beta=1$) for any number $n\ge2$ of agents.
--
--   The paper says the previously known impossibility results only cover $n=2$ (Wang et al.) and very large $n$ (Theorem 4): "WMMS allocations cannot be guaranteed when $n=2$ or when $n$ is very large, leaving it unknown for intermediate values of $n$". Theorem 5's lower bound $\alpha_n=\frac{n+\sqrt{5n^2-4n}}{2n}$ is increasing in $n$ with $\alpha_2=\frac{\sqrt3+1}2$. So it closes this gap uniformly: the bound $1.366$ for two agents persists for every $n$.
--
--   **Formalization Note** `NoAllocationBetterThan I ρ` says that no allocation is $\beta$-WMMS for any $\beta<\rho$, and `IsApproxWMMS I 1 A` says that $A$ is WMMS-fair. The proof uses the platform theorems `ChoresWMMS.theorem_5` and `ChoresWMMS.theorem_5_ratio_monotone`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1.1, p. 3: 'this implies that WMMS allocations cannot be guaranteed when n = 2 or when n is very large, leaving it unknown for intermediate values of n. To bridge this gap, we design a more general instance, which provides a lower bound for an arbitrary number of agents'; Theorem 5 and its discussion, Section 5.2, p. 17.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem no_wmms_any_n (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ (m : ℕ) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧
      NoAllocationBetterThan I ((Real.sqrt 3 + 1) / 2) ∧
      ∀ A : Fin m → Fin n, ¬ IsApproxWMMS I 1 A := by sorry

end ChoresWMMS
