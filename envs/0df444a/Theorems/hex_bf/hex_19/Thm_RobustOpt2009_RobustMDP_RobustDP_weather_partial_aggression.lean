-- Prove2me | Theorems.hex_bf.hex_19.Thm_RobustOpt2009_RobustMDP_RobustDP_weather_partial_aggression
-- name    : RobustOpt2009.RobustMDP.RobustDP.weather_partial_aggression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:37.81791+00:00
-- url     : https://prove2.me/theorems/bf19f5ac-e14d-4069-80e9-0ab4a3218f8f
-- title:
--   Flight example: partially aggressive weather rows interpolate between nominal and worst case
-- statement:
--   In the simulations of Figure 13.2 ("nature is aggressive, but not overly so"), the weather transition probabilities are chosen as $p_{g2g}=p^n_{g2g}-\xi\delta_g$ and $p_{b2b}=p^n_{b2b}+\xi\delta_b$ with $\xi\in[0,1]$. These rows are admissible. When bad weather is at least as costly, the expected next-stage value they produce interpolates linearly between the nominal value ($\xi=0$) and nature's worst case ($\xi=1$).
--
--   The weather has states $g$ (index 0) and $b$ (index 1), with uncertainty box
--
--   $$
--   U_g=\{(p_{g2g},1-p_{g2g}):|p_{g2g}-p^n_{g2g}|\le\delta_g\},\qquad U_b=\{(1-p_{b2b},p_{b2b}):|p_{b2b}-p^n_{b2b}|\le\delta_b\},
--   $$
--
--   where $0\le\delta_g\le\min[p^n_{g2g},1-p^n_{g2g}]$ and $0\le\delta_b\le\min[p^n_{b2b},1-p^n_{b2b}]$. Let $\xi\in[0,1]$, and set
--
--   $$
--   r_g=(p^n_{g2g}-\xi\delta_g,\ 1-p^n_{g2g}+\xi\delta_g),\qquad r_b=(1-p^n_{b2b}-\xi\delta_b,\ p^n_{b2b}+\xi\delta_b).
--   $$
--
--   Let $v=(v_g,v_b)$ with $v_g\le v_b$. Then:
--
--   1. $r_g\in U_g$ and $r_b\in U_b$;
--   2. $r_g^Tv=\big(p^n_{g2g}v_g+(1-p^n_{g2g})v_b\big)+\xi\delta_g(v_b-v_g)$;
--   3. $r_b^Tv=\big((1-p^n_{b2b})v_g+p^n_{b2b}v_b\big)+\xi\delta_b(v_b-v_g)$;
--   4. $r_g^Tv$ lies between the nominal value and the worst-case value $(p^n_{g2g}-\delta_g)v_g+(1-p^n_{g2g}+\delta_g)v_b$;
--   5. $r_b^Tv$ lies between the nominal value and the worst-case value $(1-p^n_{b2b}-\delta_b)v_g+(p^n_{b2b}+\delta_b)v_b$.
--
--   So the "moderately aggressive" nature used in the book's simulations is an admissible nature policy. Its one-step expected continuation value never exceeds the worst case that the robust Bellman recursion (13.3.1) guards against.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Example 13.1.1 continued, uncertainty box U, pp. 352-353; caption of Figure 13.2 (p_g2g = p^n_g2g - xi*delta, p_b2b = p^n_b2b + xi*delta, xi uniform on [0,1]), p. 355. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem weather_partial_aggression (png pnb δg δb ξ : ℝ) (hδg0 : 0 ≤ δg) (hδg1 : δg ≤ png)
    (hδg2 : δg ≤ 1 - png) (hδb0 : 0 ≤ δb) (hδb1 : δb ≤ pnb) (hδb2 : δb ≤ 1 - pnb)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (v : Fin 2 → ℝ) (hv : v 0 ≤ v 1) :
    let Ug : Set (Fin 2 → ℝ) := {p | |p 0 - png| ≤ δg ∧ p 1 = 1 - p 0}
    let Ub : Set (Fin 2 → ℝ) := {p | |p 1 - pnb| ≤ δb ∧ p 0 = 1 - p 1}
    let rg : Fin 2 → ℝ := ![png - ξ * δg, 1 - (png - ξ * δg)]
    let rb : Fin 2 → ℝ := ![1 - (pnb + ξ * δb), pnb + ξ * δb]
    rg ∈ Ug ∧ rb ∈ Ub ∧
    ∑ j, rg j * v j = (png * v 0 + (1 - png) * v 1) + ξ * δg * (v 1 - v 0) ∧
    ∑ j, rb j * v j = ((1 - pnb) * v 0 + pnb * v 1) + ξ * δb * (v 1 - v 0) ∧
    (png * v 0 + (1 - png) * v 1 ≤ ∑ j, rg j * v j ∧
      ∑ j, rg j * v j ≤ (png - δg) * v 0 + (1 - (png - δg)) * v 1) ∧
    ((1 - pnb) * v 0 + pnb * v 1 ≤ ∑ j, rb j * v j ∧
      ∑ j, rb j * v j ≤ (1 - (pnb + δb)) * v 0 + (pnb + δb) * v 1) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
