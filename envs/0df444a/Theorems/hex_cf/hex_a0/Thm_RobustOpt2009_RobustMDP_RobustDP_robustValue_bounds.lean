-- Prove2me | Theorems.hex_cf.hex_a0.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_bounds
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:14:12.667479+00:00
-- url     : https://prove2.me/theorems/cfa09874-1ece-5fac-b64c-75c712286ab8
-- title:
--   Bounds on robust values: $\alpha_N+(N-t)\alpha\le v_t\le\beta_N+(N-t)\beta$
-- statement:
--   The robust Bellman values are bounded by the cost bounds times the remaining horizon.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Its uncertainty sets $\mathcal P_t(i,a)$ are nonempty, closed and contained in the probability simplex. Assume the stage and terminal costs satisfy
--
--   $$
--   \alpha\le c_t(i,a)\le\beta,\qquad \alpha_N\le c_N(i)\le\beta_N
--   $$
--
--   for all $t<N$, states $i$ and actions $a$. Let $v_t$ be the robust Bellman recursion (13.3.1). Then for every stage $t$ and every state $i$,
--
--   $$
--   \alpha_N+(N-t)_+\,\alpha\ \le\ v_t(i)\ \le\ \beta_N+(N-t)_+\,\beta .
--   $$
--
--   By Theorem 13.3.1, $v_t(i)$ is the optimal worst-case expected cost from stage $t$ in state $i$. The bounds express that each of the $N-t$ remaining stages contributes a cost between $\alpha$ and $\beta$, whatever the controller and nature do. In particular, the optimal robust cost $\psi_N=q_0^\top v_0$ lies in $[\alpha_N+N\alpha,\ \beta_N+N\beta]$.
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1) and optimal value psi_N = q_0^T v_0, p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_bounds {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (α β αN βN : ℝ) (hc : ∀ t i a, α ≤ M.cost t i a ∧ M.cost t i a ≤ β)
    (hT : ∀ i, αN ≤ M.terminal i ∧ M.terminal i ≤ βN) :
    ∀ (t : ℕ) (i : Fin n),
      αN + ((N - t : ℕ) : ℝ) * α ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ βN + ((N - t : ℕ) : ℝ) * β := by sorry

end RobustOpt2009.RobustMDP.RobustDP
