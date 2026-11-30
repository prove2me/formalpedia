-- Prove2me | Theorems.hex_91.hex_6d.Thm_RobustOpt2009_RobustMDP_RobustDP_value_lipschitz_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_lipschitz_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:55:08.210919+00:00
-- url     : https://prove2.me/theorems/916d7a0e-0598-5164-ab68-a07bee72b9ec
-- title:
--   Robust Bellman values are 1-Lipschitz in the costs: $|v_t-v'_t|\le\delta+(N-t)\varepsilon$
-- statement:
--   The robust Bellman values depend Lipschitz-continuously on the cost data, with constant one per remaining stage.
--
--   Let $\mathcal M$ and $\mathcal M'$ be two finite-horizon robust Markov decision models with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. They have the same uncertainty sets $\mathcal P_t(i,a)$ (nonempty, closed, inside the probability simplex), but possibly different stage costs $c_t, c'_t$ and terminal costs $c_N, c'_N$. Suppose that for some $\varepsilon,\delta\in\mathbb R$,
--
--   $$
--   |c_t(i,a)-c'_t(i,a)|\le\varepsilon\quad\text{and}\quad |c_N(i)-c'_N(i)|\le\delta
--   $$
--
--   for all $t<N$, states $i$ and actions $a$. Let $v_t$ and $v'_t$ be the robust Bellman recursions (13.3.1) of the two models. Then for every stage $t$ and state $i$,
--
--   $$
--   |v_t(i)-v'_t(i)|\ \le\ \delta+(N-t)_+\,\varepsilon .
--   $$
--
--   By Theorem 13.3.1, $q^\top v_0$ is the optimal robust cost $\psi_N$. So this bounds how much the optimal value of the robust control problem (13.2.3) can change under perturbations of the costs, uniformly over the uncertainty sets.
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$. For $t\ge N$ the bound reduces to $\delta$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3: robust Bellman recursion (13.3.1) and optimal value psi_N = q_0^T v_0 in Theorem 13.3.1, p. 350 (sensitivity of the recursion to the cost data). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_lipschitz_costs {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (ε δ : ℝ)
    (hc : ∀ t i a, |M.cost t i a - M'.cost t i a| ≤ ε)
    (hT : ∀ i, |M.terminal i - M'.terminal i| ≤ δ) :
    ∀ (t : ℕ) (i : Fin n),
      |Robust.robustValue M t i - Robust.robustValue M' t i| ≤ δ + ((N - t : ℕ) : ℝ) * ε := by sorry

end RobustOpt2009.RobustMDP.RobustDP
