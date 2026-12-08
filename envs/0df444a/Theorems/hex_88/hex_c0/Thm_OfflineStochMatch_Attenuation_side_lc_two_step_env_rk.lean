-- Prove2me | Theorems.hex_88.hex_c0.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rk
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_rk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:20:08.391705+00:00
-- url     : https://prove2.me/theorems/88c01414-5b81-5a21-a16f-513217209dde
-- title:
--   Patience-two envelope inequality at $R=(1-p)\kappa$: explicit form
-- statement:
--   This is an **explicit** inequality equivalent to a lower bound for the endpoint $R=r\kappa$ of `side_lc_two_step_env_lo`; it involves no envelope functions.
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $J_k=\int_0^1v^ke^{-vK}\,dv$. Let $\kappa\le K\le 1+r\kappa$ and put $K_r=K-\kappa$,
--   $$\alpha(v)=r\,(a-\kappa e^{-v\kappa}),\qquad E(v)=(vK_r)^2+2K_r\Big(\frac{va(1-v)}{2}+\frac{v^2a^2}{4}\Big).$$
--   Then
--   $$
--   0\le\int_0^1(1-vK_r)\,\alpha(v)\,dv-r(\kappa-a)\int_0^{p/2}E(v)\,dv+(\kappa-a)\big(J_0+r\kappa J_1\big)-(\kappa-\dot\kappa)\big(J_1+r\kappa J_2-rJ_1\big).
--   $$
--
--   **Role.** At $R=r\kappa$ the rest carries no $r$-mass. The coupled branch $\min\{Q_{\rm lo}\alpha,Q_{\rm hi}\alpha\}$ is then at least $(1-vK_r)\alpha-r(\kappa-a)E(v)\mathbf 1_{v\le p/2}$, by Bernoulli's inequality for $Q_{\rm lo}=(1-v\bar a)^{K_r/\bar a}$, a quadratic bound for $Q_{\rm hi}$, and $\alpha\ge0$ for $v\ge p/2$. All integrals here have closed forms in $e^{-\kappa}$ and $e^{-K}$. Numerically the right-hand side divided by $a^2$ is at least about $0.051$ (attained at $a=1$, $p=0$, $K=2$) and is decreasing in $K$.
--
--   **Formalization Note.** The correction terms are written with explicit integrals instead of $J_k$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); endpoint R = (1-p)kappa of side_lc_two_step_env_lo in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_rk (a p K : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hK0 : a / (1 - p * a / 2) ≤ K) (hK1 : K ≤ 1 + (1 - p) * (a / (1 - p * a / 2))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K - a / (1 - p * a / 2))) *
          ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a)))
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
