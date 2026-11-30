-- Prove2me | Theorems.hex_6c.hex_91.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_price_of_robustness
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_price_of_robustness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:54.154247+00:00
-- url     : https://prove2.me/theorems/6c91935c-1bd2-5f03-847c-5e59e52bea62
-- title:
--   Price of robustness for interval uncertainty: $v^{nom}_t\le v_t\le v^{nom}_t+(N-t)\Delta K$
-- statement:
--   This lemma bounds the price of robustness for interval uncertainty: how much the robust optimal costs can exceed the nominal ones.
--
--   Consider a finite-horizon robust Markov decision model $\mathcal M$ with two states $\{0,1\}$, a nonempty finite action set and horizon $N$. Its uncertainty sets are intervals around nominal transition probabilities:
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),1-p^n_t(i,a)\}.
--   $$
--
--   Let $\mathcal M_0$ be the nominal model, with the same costs and radius $0$, so its rows are just the nominal rows. Let $v$ and $v^{\rm nom}$ be the robust Bellman recursions (13.3.1) of the two models. Assume that all radii are at most $\Delta$, and that the robust values have bounded spread, $|v_s(0)-v_s(1)|\le K$ for all stages $s$. Then for every stage $t$ and state $i$,
--
--   $$
--   v^{\rm nom}_t(i)\ \le\ v_t(i)\ \le\ v^{\rm nom}_t(i)+(N-t)_+\,\Delta\,K .
--   $$
--
--   The robust optimal cost thus exceeds the nominal one by at most the per-stage robustness premium $\Delta K$ times the number of remaining stages. In the flight example ($\Delta=0.075$), the extra fuel the robust routing policy guarantees to account for is at most linear in the remaining flight time.
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$. The nominal model is encoded as the interval model with radius identically $0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1), p. 350; Example 13.1.1 continued, pp. 352-353 (nominal vs robust routing under the weather uncertainty box). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_price_of_robustness {m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model 2 m N)
    (hD : M0.toData = M.toData) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows0 : ∀ t i a, M0.rows t i a = {p | |p 0 - pn t i a| ≤ 0 ∧ p 1 = 1 - p 0})
    (Δ K : ℝ) (hΔ : ∀ t i a, δ t i a ≤ Δ)
    (hK : ∀ s : ℕ, |Robust.robustValue M s 0 - Robust.robustValue M s 1| ≤ K) :
    ∀ (t : ℕ) (i : Fin 2),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (Δ * K) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
