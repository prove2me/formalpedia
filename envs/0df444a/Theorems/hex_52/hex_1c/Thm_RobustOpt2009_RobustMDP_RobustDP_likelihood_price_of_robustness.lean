-- Prove2me | Theorems.hex_52.hex_1c.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_price_of_robustness
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_price_of_robustness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:55.17366+00:00
-- url     : https://prove2.me/theorems/521ce8cf-c4c3-599e-923f-aac0348edcac
-- title:
--   Price of robustness for the likelihood model is $O(\sqrt{\rho})$
-- statement:
--   The price of robustness for the likelihood uncertainty model (13.2.1) is at most $\sqrt{2\rho}$ times a bound on the value function, per remaining stage.
--
--   Let $M_0$ be a nominal finite-horizon Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, whose transition rows are fixed reference distributions $q^a_{ti}\in\Delta_n$ with $q^a_{ti}(j)>0$, for example the maximum-likelihood estimates of Example 13.2.1; formally $\mathcal P^{(0)}_t(i,a)=\{q^a_{ti}\}$. Let $M$ be the robust model with the same costs and the likelihood uncertainty sets (13.2.1) of level $\rho\ge0$:
--   $$
--   \mathcal P_t(i,a)=\Big\{p\in\Delta_n,\ p>0:\ L(p)=\sum_jq^a_{ti}(j)\ln\frac{q^a_{ti}(j)}{p_j}\le\rho\Big\}.
--   $$
--   Let $v^{(0)}$ and $v^*$ be the value functions of (13.3.1) for $M_0$ and $M$, and suppose $|v^{(0)}_s(j)|\le B$ for all $s,j$. Then for all $t$ and $i$,
--   $$
--   v^{(0)}_t(i)\ \le\ v^*_t(i)\ \le\ v^{(0)}_t(i)+(N-t)^+\sqrt{2\rho}\,B .
--   $$
--
--   The likelihood model mirrors the entropy model, with the roles of $p$ and $q$ exchanged in the divergence. Since Pinsker's inequality holds in either order, the price of robustness of the likelihood Robust Counterpart is also $O(\sqrt\rho)$ in the uncertainty level.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2 uncertainty model (c) likelihood (13.2.1), p. 347, and Example 13.2.1, p. 348; Theorem 13.3.1 recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_price_of_robustness {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < qn t i a j)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, qn t i a j * Real.log (qn t i a j / p j) ≤ ρ})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (B : ℝ) (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤
        Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (Real.sqrt (2 * ρ) * B) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
