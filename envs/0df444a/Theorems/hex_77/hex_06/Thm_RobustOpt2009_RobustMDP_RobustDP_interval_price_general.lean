-- Prove2me | Theorems.hex_77.hex_06.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_price_general
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_price_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:53.986376+00:00
-- url     : https://prove2.me/theorems/7706e9c8-798f-5c9c-8056-c11182023b42
-- title:
--   Price of robustness for general interval models: at most $(N-t)WS/2$
-- statement:
--   The price of robustness for the interval uncertainty model with any number of states is at most half the total interval width times the span of the nominal value function, per remaining stage.
--
--   Let $M_0$ be a nominal finite-horizon Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, with fixed transition rows $q^a_{ti}$; formally $\mathcal P^{(0)}_t(i,a)=\{q^a_{ti}\}$, and $\sum_jq^a_{ti}(j)=1$. Let $M$ be the robust model with the same costs and the interval uncertainty sets of Section 13.2(b):
--   $$
--   \mathcal P_t(i,a)=\Big\{p:\ \underline p^a_{ti}\le p\le\overline p^a_{ti},\ \sum_jp_j=1\Big\},
--   $$
--   which contain the nominal rows: $\underline p^a_{ti}\le q^a_{ti}\le\overline p^a_{ti}$. Assume the total interval widths are bounded, $\sum_j(\overline p^a_{ti}(j)-\underline p^a_{ti}(j))\le W$, and that the nominal value function $v^{(0)}$ of (13.3.1) has span at most $S$: $|v^{(0)}_s(j)-v^{(0)}_s(k)|\le S$ for all $s,j,k$. Then the robust value function $v^*$ of $M$ satisfies, for all $t,i$,
--   $$
--   v^{(0)}_t(i)\ \le\ v^*_t(i)\ \le\ v^{(0)}_t(i)+(N-t)^+\,\frac{WS}{2}.
--   $$
--
--   This extends the two-state weather-box estimate of the flight example to interval models with any number of states. The robustness premium is controlled by how wide the confidence intervals are in total, and by how much the nominal cost-to-go varies across states.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2 uncertainty model (b) interval, p. 347; Theorem 13.3.1 recursion (13.3.1), pp. 349-350; Table 13.1, p. 354. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_price_general {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn lo hi : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hq : ∀ t i a j, lo t i a j ≤ qn t i a j ∧ qn t i a j ≤ hi t i a j)
    (hq1 : ∀ t i a, ∑ j, qn t i a j = 1)
    (hrows : ∀ t i a, M.rows t i a =
      {p | (∀ j, lo t i a j ≤ p j ∧ p j ≤ hi t i a j) ∧ ∑ j, p j = 1})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (W S : ℝ) (hW : ∀ t i a, ∑ j, (hi t i a j - lo t i a j) ≤ W)
    (hS : ∀ s j k, |Robust.robustValue M0 s j - Robust.robustValue M0 s k| ≤ S) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (W * S / 2) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
