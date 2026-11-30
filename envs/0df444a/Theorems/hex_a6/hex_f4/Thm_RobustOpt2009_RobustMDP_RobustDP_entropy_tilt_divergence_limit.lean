-- Prove2me | Theorems.hex_a6.hex_f4.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilt_divergence_limit
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_tilt_divergence_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:57.233746+00:00
-- url     : https://prove2.me/theorems/a6f499a6-3ce6-5ff0-9781-4f07818eeffd
-- title:
--   Tilted divergence tends to $-\ln Q^\star$
-- statement:
--   Limit of the divergence of the exponentially tilted distributions as the tilt grows.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ attain its maximum $b=v_{j^\star}$. For $\beta\in\mathbb R$ let $p^\beta_j=q_je^{\beta v_j}/\sum_kq_ke^{\beta v_k}$, and let
--   $$
--   Q^\star=\sum_{j:\,v_j=b}q_j .
--   $$
--   Then
--   $$
--   \lim_{\beta\to+\infty}D(p^\beta\|q)=\lim_{\beta\to+\infty}\sum_jp^\beta_j\ln\frac{p^\beta_j}{q_j}=-\ln Q^\star .
--   $$
--
--   In the entropy model of Section 13.2(d), the worst case for the robust recursion (13.3.1) is a tilted distribution whose divergence equals the level $\rho$. This limit shows that every level $\rho<-\ln Q^\star$ is exceeded by $D(p^\beta\|q)$ for some finite $\beta$, so the tilted worst case exists for all such $\rho$. Larger levels are covered by the saturation regime.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_tilt_divergence_limit {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax) :
    Filter.Tendsto (fun β : ℝ => ∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) *
        Real.log ((q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) / q j))
      Filter.atTop
      (nhds (-Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j))) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
