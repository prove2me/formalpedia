-- Prove2me | Theorems.hex_62.hex_42.Thm_RobustOpt2009_RobustMDP_RobustDP_cost_eq_of_attaining
-- name    : RobustOpt2009.RobustMDP.RobustDP.cost_eq_of_attaining
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:29.607922+00:00
-- url     : https://prove2.me/theorems/6242f606-1f13-40db-98dd-4165385c8f4d
-- title:
--   Cost of a nature policy whose rows attain the policy recursion
-- statement:
--   In the finite-horizon robust model, fix a control $u$ and an admissible nature policy $p$. Assume every row of $p$ used by $u$ attains the maximum in recursion (13.3.4), that is,
--   $$\sum_j p^{u_t(i)}_{ti}(j)\,v^u_{t+1}(j)=\max_{p'\in P^{u_t(i)}_{ti}}\sum_j p'(j)\,v^u_{t+1}(j)$$
--   for every $t<N$ and $i$. Then for every stage $t$ and every vector $q\in\mathbb R^n$,
--   $$C_t(u,p;q)=\sum_i q(i)\,v^u_t(i).$$
--
--   This shows that maximizing rows chosen stagewise realize the worst-case cost of the control. It is the step behind the statement that the rows (13.3.3) form a worst-case nature policy.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Theorem 13.3.1, recursions (13.3.3)-(13.3.4), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem cost_eq_of_attaining {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (P : Robust.Nature M)
    (H : ∀ (t : Fin N) (i : Fin n),
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * Robust.policyValue M u (t.val + 1) j) ''
        M.rows t i (u t i)) (∑ j, P.val t i (u t i) j * Robust.policyValue M u (t.val + 1) j))
    (t : ℕ) (q : Fin n → ℝ) :
    Robust.costFrom M.toData u P.val t q = ∑ i, q i * Robust.policyValue M u t i := by sorry

end RobustOpt2009.RobustMDP.RobustDP
