-- Prove2me | Theorems.hex_d8.hex_6c.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_bounds
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:27:16.889119+00:00
-- url     : https://prove2.me/theorems/d86c586c-7e9e-59f5-bcef-ae59421131cd
-- title:
--   Bounds on worst-case strategy values: $\alpha_N+(N-t)\alpha\le v^u_t\le\beta_N+(N-t)\beta$
-- statement:
--   The worst-case value function of any fixed strategy is bounded by the cost bounds times the remaining horizon.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Its uncertainty sets $\mathcal P_t(i,a)$ are nonempty, closed and contained in the probability simplex. Assume the stage and terminal costs satisfy
--
--   $$
--   \alpha\le c_t(i,a)\le\beta,\qquad \alpha_N\le c_N(i)\le\beta_N .
--   $$
--
--   Let $u$ be any control strategy, and let $v^u$ be its worst-case value function, given by the recursion (13.3.4). Then for every stage $t$ and every state $i$,
--
--   $$
--   \alpha_N+(N-t)_+\,\alpha\ \le\ v^u_t(i)\ \le\ \beta_N+(N-t)_+\,\beta .
--   $$
--
--   So the worst-case cost of any strategy over the remaining $N-t$ stages lies within the range dictated by the cost bounds, independently of the strategy and of the uncertainty sets.
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case value recursion (13.3.4), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_bounds {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (α β αN βN : ℝ) (hc : ∀ t i a, α ≤ M.cost t i a ∧ M.cost t i a ≤ β)
    (hT : ∀ i, αN ≤ M.terminal i ∧ M.terminal i ≤ βN) :
    ∀ (t : ℕ) (i : Fin n),
      αN + ((N - t : ℕ) : ℝ) * α ≤ Robust.policyValue M u t i ∧
      Robust.policyValue M u t i ≤ βN + ((N - t : ℕ) : ℝ) * β := by sorry

end RobustOpt2009.RobustMDP.RobustDP
