-- Prove2me | Theorems.hex_b6.hex_ac.Thm_RobustOpt2009_RobustMDP_RobustDP_nominal_policy_robust_loss
-- name    : RobustOpt2009.RobustMDP.RobustDP.nominal_policy_robust_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:18:43.886264+00:00
-- url     : https://prove2.me/theorems/b6acfdc4-b8f2-5fc5-a6b0-04ee39c45dc6
-- title:
--   Robust suboptimality of the nominal policy is at most $(N-t)\delta B$
-- statement:
--   Robust suboptimality of the nominal policy: the policy that is optimal for nominal transition probabilities loses at most $\delta B$ per remaining stage in worst-case cost, when the uncertainty sets are within $\ell_1$-distance $\delta$ of the nominal rows.
--
--   Let $M_0$ (nominal) and $M$ (robust) be finite-horizon robust Markov decision models with $n$ states, $m\ge1$ actions and horizon $N$, with the same costs. Assume:
--
--   1. the nominal sets are contained in the robust ones, $\mathcal P^{(0)}_t(i,a)\subseteq\mathcal P_t(i,a)$;
--   2. every robust row is $\delta$-close to a nominal row: for each $q\in\mathcal P_t(i,a)$ there is $p\in\mathcal P^{(0)}_t(i,a)$ with $\sum_j|q_j-p_j|\le\delta$;
--   3. the nominal value function satisfies $|v^{(0)}_s(j)|\le B$ for all $s,j$.
--
--   Let $u^N$ be a nominal optimal policy, that is, greedy in the sense of (13.3.2) for $M_0$. Then its worst-case value function $v^{u^N}$ in the robust model, from (13.3.4), satisfies
--   $$
--   v^*_t(i)\ \le\ v^{u^N}_t(i)\ \le\ v^*_t(i)+(N-t)^+\,\delta B\qquad\text{for all }t,i,
--   $$
--   where $v^*$ is the robust value function of $M$.
--
--   This bounds the gap illustrated in Table 13.2 of the flight example: when nature is aggressive, the nominal routing policy pays a premium over the robust policy. That premium is at most $\delta B$ per remaining stage, so it is small when the uncertainty sets are tight.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: rules (13.3.1), (13.3.2), (13.3.4), pp. 349-350; Example 13.1.1 continued, Tables 13.1-13.2 (nominal vs robust policy under aggressive nature), pp. 353-354. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem nominal_policy_robust_loss {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (δ B : ℝ)
    (hsub : ∀ t i a, M0.rows t i a ⊆ M.rows t i a)
    (hclose : ∀ t i a, ∀ q ∈ M.rows t i a, ∃ p ∈ M0.rows t i a, ∑ j, |q j - p j| ≤ δ)
    (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B)
    (uN : Robust.Control n m N) (hN : Robust.Greedy M0 uN) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.policyValue M uN t i ∧
      Robust.policyValue M uN t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * B) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
