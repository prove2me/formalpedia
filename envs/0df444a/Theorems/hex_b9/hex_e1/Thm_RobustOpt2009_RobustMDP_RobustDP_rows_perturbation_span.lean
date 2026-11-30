-- Prove2me | Theorems.hex_b9.hex_e1.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation_span
-- name    : RobustOpt2009.RobustMDP.RobustDP.rows_perturbation_span
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:00:45.285014+00:00
-- url     : https://prove2.me/theorems/b9e1a2ce-a1fe-46cc-bad9-90a84aceac31
-- title:
--   Span-based sensitivity of robust values to the uncertainty sets
-- statement:
--   A sharpened sensitivity bound for the robust Bellman recursion under perturbation of the uncertainty sets: the error per stage is $\delta$ times half the span of the value function, rather than its sup-norm.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m\ge1$ actions, horizon $N$, the same stage costs $c_t(i,a)$ and terminal cost $c_N$, and rectangular uncertainty sets $\mathcal P_t(i,a),\mathcal P'_t(i,a)\subseteq\Delta_n$. Assume every admissible row of $M'$ is $\delta$-close to an admissible row of $M$:
--   $$
--   \forall q\in\mathcal P'_t(i,a)\ \ \exists p\in\mathcal P_t(i,a):\quad \sum_j|q_j-p_j|\le\delta .
--   $$
--
--   1. If the robust value function $v^*$ of $M$ from (13.3.1) has span at most $S$, that is $|v^*_s(j)-v^*_s(k)|\le S$ for all $s,j,k$, then
--   $$
--   v'^*_t(i)\le v^*_t(i)+(N-t)^+\,\frac{\delta S}{2}\qquad\text{for all } t,i.
--   $$
--   2. If, for a fixed strategy $u$, the worst-case value function $v^u$ of $M$ from (13.3.4) has span at most $S$, then
--   $$
--   v'^u_t(i)\le v^u_t(i)+(N-t)^+\,\frac{\delta S}{2}\qquad\text{for all } t,i.
--   $$
--
--   Since probability vectors have equal total mass, the difference $(q-p)^Tv$ is unchanged when a constant is added to $v$. Only the oscillation of the cost-to-go across states matters, and choosing the midpoint of its range as the reference constant gives the factor $1/2$. The span is typically much smaller than the sup-norm, for example when all costs-to-go are large but similar, so this bound is sharper than the sup-norm version.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursions (13.3.1), (13.3.4), pp. 349-350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem rows_perturbation_span {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (δ S : ℝ)
    (hrows : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ) :
    ((∀ s j k, |Robust.robustValue M s j - Robust.robustValue M s k| ≤ S) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.robustValue M' t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * (δ * S / 2)) ∧
    (∀ u : Robust.Control n m N, (∀ s j k, |Robust.policyValue M u s j - Robust.policyValue M u s k| ≤ S) →
      ∀ (t : ℕ) (i : Fin n),
        Robust.policyValue M' u t i ≤ Robust.policyValue M u t i + ((N - t : ℕ) : ℝ) * (δ * S / 2)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
