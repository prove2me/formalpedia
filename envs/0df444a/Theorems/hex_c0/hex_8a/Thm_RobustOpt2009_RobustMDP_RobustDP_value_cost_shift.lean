-- Prove2me | Theorems.hex_c0.hex_8a.Thm_RobustOpt2009_RobustMDP_RobustDP_value_cost_shift
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_cost_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:55:16.983778+00:00
-- url     : https://prove2.me/theorems/c08a4ad9-258b-5bd6-9258-0aba611757e0
-- title:
--   Constant cost shifts translate robust and worst-case values by $\kappa_0+(N-t)\kappa$
-- statement:
--   Shifting all stage costs by a constant $\kappa$ and the terminal cost by a constant $\kappa_0$ shifts the robust value function (13.3.1) and every worst-case value function (13.3.4) by exactly $\kappa_0$ plus $\kappa$ times the number of remaining stages.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m\ge1$ actions and horizon $N$, sharing the same uncertainty sets. Assume
--
--   $$
--   c'_t(i,a)=c_t(i,a)+\kappa,\qquad c'_N(i)=c_N(i)+\kappa_0 .
--   $$
--
--   Then for every stage $t$, state $i$ and control strategy $u$,
--
--   $$
--   v'^{*}_t(i)=v^*_t(i)+\kappa_0+(N-t)^+\kappa,\qquad v'^{u}_t(i)=v^u_t(i)+\kappa_0+(N-t)^+\kappa,
--   $$
--
--   where $(N-t)^+=\max(N-t,0)$ is the number of remaining stages.
--
--   Constant shifts in the costs therefore leave the optimal control rule (13.3.2) and nature's worst-case rule (13.3.3) unchanged. The robust Bellman operator commutes with adding constants, a basic structural property of (13.3.1) that complements its monotonicity, Lipschitz continuity and positive homogeneity.
--
--   **Formalization Note.** $(N-t)^+$ is Lean's truncated natural subtraction `N - t`, cast to $\mathbb R$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursions (13.3.1) and (13.3.4), and rules (13.3.2)-(13.3.3), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_cost_shift {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (κ κ0 : ℝ)
    (hc : ∀ t i a, M'.cost t i a = M.cost t i a + κ)
    (hT : ∀ i, M'.terminal i = M.terminal i + κ0) :
    (∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M' t i = Robust.robustValue M t i + (κ0 + ((N - t : ℕ) : ℝ) * κ)) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ) (i : Fin n),
      Robust.policyValue M' u t i = Robust.policyValue M u t i + (κ0 + ((N - t : ℕ) : ℝ) * κ)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
