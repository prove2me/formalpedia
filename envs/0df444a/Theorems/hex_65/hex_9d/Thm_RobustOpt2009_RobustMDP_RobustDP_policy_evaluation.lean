-- Prove2me | Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
-- name    : RobustOpt2009.RobustMDP.RobustDP.policy_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:24.150863+00:00
-- url     : https://prove2.me/theorems/659dd85a-211e-4c0e-a441-4bff389e8248
-- title:
--   Robust policy evaluation (13.3.4)
-- statement:
--   Consider a finite-horizon robust model with nonempty closed uncertainty sets $P^a_{ti}$ of probability vectors, chosen independently by nature (rectangular uncertainty). Fix a control $u$. Define $v^u$ by recursion (13.3.4):
--   $$v^u_N=c_N,\qquad v^u_t(i)=c_t(i,u_t(i))+\max_{p\in P^{u_t(i)}_{ti}}\sum_j p(j)v^u_{t+1}(j).$$
--   For every stage $t$ and every nonnegative vector $q\in\mathbb R^n_{\ge0}$, the largest expected cost from stage $t$ over all admissible nature policies is attained, and
--   $$\max_{p}\ C_t(u,p;q)=\sum_i q(i)\,v^u_t(i).$$
--   Here $C_t(u,p;q)$ is the forward-defined expected cost from stage $t$ with initial vector $q$.
--
--   This is the book's evaluation of the effect of uncertainty on a given strategy. With $q=\delta_i$ it identifies $v^u_t(i)$ as the worst-case cost-to-go of $u$ from state $i$ at time $t$.
--
--   **Formalization Note** Stages $t\ge N$ are allowed; there the cost is the terminal cost. The maximum is expressed as `IsGreatest` over the range of costs of nature policies.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Theorem 13.3.1, recursion (13.3.4), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policy_evaluation {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (t : ℕ) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    IsGreatest (Set.range fun P : Robust.Nature M => Robust.costFrom M.toData u P.val t q)
      (∑ i, q i * Robust.policyValue M u t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
