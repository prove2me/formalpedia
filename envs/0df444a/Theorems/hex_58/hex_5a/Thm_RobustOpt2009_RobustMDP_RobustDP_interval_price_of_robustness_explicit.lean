-- Prove2me | Theorems.hex_58.hex_5a.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_price_of_robustness_explicit
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_price_of_robustness_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:08:18.20838+00:00
-- url     : https://prove2.me/theorems/585ad8f5-5234-5b26-9dd3-41dd7387ba5c
-- title:
--   Explicit price of robustness: $v_t-v^{nom}_t\le(N-t)\Delta[(\beta_N-\alpha_N)+N(\beta-\alpha)]$
-- statement:
--   This lemma gives an explicit price-of-robustness bound for interval uncertainty, in terms of the cost data only.
--
--   Consider a finite-horizon robust Markov decision model $\mathcal M$ with two states $\{0,1\}$, a nonempty finite action set and horizon $N$. Its uncertainty sets are intervals around nominal transition probabilities,
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),1-p^n_t(i,a)\},
--   $$
--
--   with all radii at most $\Delta$. Let $\mathcal M_0$ be the nominal model, with the same costs and radius $0$. Assume the costs are bounded,
--
--   $$
--   \alpha\le c_t(i,a)\le\beta,\qquad \alpha_N\le c_N(i)\le\beta_N,\qquad \alpha\le\beta .
--   $$
--
--   Let $v$ and $v^{\rm nom}$ be the robust Bellman recursions (13.3.1) of the two models. Then for every stage $t$ and state $i$,
--
--   $$
--   v^{\rm nom}_t(i)\ \le\ v_t(i)\ \le\ v^{\rm nom}_t(i)+(N-t)_+\,\Delta\,\big[(\beta_N-\alpha_N)+N(\beta-\alpha)\big].
--   $$
--
--   The bound quantifies the conservativeness of the robust counterpart (13.2.3) in the setting of the flight example. The extra worst-case cost guaranteed by robust planning is at most the uncertainty radius times the cost range, accumulated over the remaining horizon.
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$. The nominal model is the interval model with radius $0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1), p. 350; robust counterpart (13.2.3), p. 349; Example 13.1.1 continued, pp. 352-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_price_of_robustness_explicit {m N : ℕ} [Nonempty (Fin m)]
    (M M0 : Robust.Model 2 m N)
    (hD : M0.toData = M.toData) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows0 : ∀ t i a, M0.rows t i a = {p | |p 0 - pn t i a| ≤ 0 ∧ p 1 = 1 - p 0})
    (Δ : ℝ) (hΔ : ∀ t i a, δ t i a ≤ Δ)
    (α β αN βN : ℝ) (hαβ : α ≤ β) (hc : ∀ t i a, α ≤ M.cost t i a ∧ M.cost t i a ≤ β)
    (hT : ∀ i, αN ≤ M.terminal i ∧ M.terminal i ≤ βN) :
    ∀ (t : ℕ) (i : Fin 2),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i +
        ((N - t : ℕ) : ℝ) * (Δ * ((βN - αN) + (N : ℝ) * (β - α))) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
