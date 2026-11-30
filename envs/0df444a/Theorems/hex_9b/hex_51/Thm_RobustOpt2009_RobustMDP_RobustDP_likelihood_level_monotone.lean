-- Prove2me | Theorems.hex_9b.hex_51.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_level_monotone
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_level_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:50:35.660793+00:00
-- url     : https://prove2.me/theorems/9b511d70-db0e-420c-8438-66b18d89274b
-- title:
--   Likelihood model: robust value is monotone in the uncertainty level and nominal at level 0
-- statement:
--   For the likelihood uncertainty model (13.2.1), the robust value of Theorem 13.3.1 is nondecreasing in the uncertainty level $\rho$. At level $0$ it reduces to the classical Bellman recursion under the reference distributions, for example the maximum-likelihood estimates of Example 13.2.1.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with the same costs and terminal costs. Fix reference distributions $q_t(i,a)\in\Delta_n$ with all entries positive. Suppose the uncertainty sets are likelihood models with levels $\rho_t(i,a)\le\rho'_t(i,a)$:
--
--   $$
--   \mathcal P_t(i,a)=\Big\{p\in\Delta_n,\ p>0:\ \sum_jq_t(i,a)(j)\ln\frac{q_t(i,a)(j)}{p(j)}\le\rho_t(i,a)\Big\},
--   $$
--
--   and similarly $\mathcal P'_t(i,a)$ with $\rho'$. Then:
--
--   1. $v^*_t\le v'^{*}_t$ componentwise for every stage $t$;
--   2. if $\rho\equiv0$, then for every $t<N$,
--   $$
--   v^*_t(i)=\min_a\Big[c_t(i,a)+\sum_jq_t(i,a)(j)\,v^*_{t+1}(j)\Big],
--   $$
--   the nominal dynamic programming recursion.
--
--   This combines the remark after (13.2.1), "when $\rho=0$, the set $\mathcal P(\rho)$ becomes the singleton $\{q\}$", with Theorem 13.3.1. The robust policy at level $0$ is the nominal policy of the estimated model, and robustness is bought by raising $\rho$.
--
--   **Formalization Note.** $p>0$ is required because $L(p)=+\infty$ on the boundary of the simplex. The statement is the hypothesis `M.rows t i a = {...}` for every $(t,i,a)$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 item (c), likelihood model (13.2.1) and the remark 'when rho = 0, the set P(rho) becomes the singleton {q}'; Example 13.2.1, pp. 347-348; Theorem 13.3.1, recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_level_monotone {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (q : Robust.Transition n m N)
    (hq : ∀ t i a, q t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < q t i a j)
    (ρ ρ' : Fin N → Fin n → Fin m → ℝ) (hρ : ∀ t i a, ρ t i a ≤ ρ' t i a)
    (hM : ∀ t i a, M.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, q t i a j * Real.log (q t i a j / p j) ≤ ρ t i a ∧ ∀ j, 0 < p j})
    (hM' : ∀ t i a, M'.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, q t i a j * Real.log (q t i a j / p j) ≤ ρ' t i a ∧ ∀ j, 0 < p j}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    ((∀ t i a, ρ t i a = 0) → ∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, q ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
