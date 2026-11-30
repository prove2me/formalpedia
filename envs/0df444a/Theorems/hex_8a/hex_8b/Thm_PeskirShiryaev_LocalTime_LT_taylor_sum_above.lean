-- Prove2me | Theorems.hex_8a.hex_8b.Thm_PeskirShiryaev_LocalTime_LT_taylor_sum_above
-- name    : PeskirShiryaev.LocalTime.LT.taylor_sum_above
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:46:02.829739+00:00
-- url     : https://prove2.me/theorems/8a8b8ce8-44ba-45d7-a443-343f72ac3a8d
-- title:
--   Second-order Taylor sums above a curve
-- statement:
--   Let $c:\mathbb R_{\ge0}\to\mathbb R$ be a continuous curve of locally bounded variation, and let $F,F_t,F_x,F_{xx}:\mathbb R_{\ge0}\times\mathbb R\to\mathbb R$ be jointly continuous functions such that, at every point $(t,x)$ strictly above the curve ($x>c(t)$), $F_t$ is the (right) time derivative of $F$, $F_x$ the space derivative and $F_{xx}$ the second space derivative. Let $z$ be a continuous path staying (weakly) above the curve, $z(s)\ge c(s)$ for all $s$. For the dyadic partition $t^n_k=\min(k2^{-n},t)$, $k=0,\dots,N_n=\lceil 2^n t\rceil$, of $[0,t]$ write $\Delta_k z = z(t^n_{k+1})-z(t^n_k)$ and
--
--   $$
--   R_n=\sum_{k<N_n}\Big(F(t^n_{k+1},z(t^n_{k+1}))-F(t^n_k,z(t^n_k))-F_t(t^n_k,z(t^n_k))\,(t^n_{k+1}-t^n_k)-F_x(t^n_k,z(t^n_k))\,\Delta_k z-\tfrac12F_{xx}(t^n_k,z(t^n_k))\,(\Delta_k z)^2\Big).
--   $$
--
--   Then for every $\eta>0$ there is $n_0$ such that for all $n\ge n_0$
--
--   $$
--   |R_n|\le \eta\Big(1+\sum_{k<N_n}(\Delta_k z)^2\Big).
--   $$
--
--   This deterministic second-order Taylor estimate is the pathwise core of Itô's formula on the closed region above a curve: applied to a semimartingale path, the quadratic sums stay bounded in probability, so the Taylor remainder vanishes in the limit even though $F$ is only differentiable strictly above the curve.
--
--   **Formalization Note** The hypotheses on $F$ are packaged in `C12Above`; the curve is a `RegularCurve` (continuous with bounded variation on each $[0,T]$).
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3 (stochastic integration, Itô formula, local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535.

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.taylor_sum_above 
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : C12Above c F Ft Fx Fxx) {z : ℝ≥0 → ℝ} (hz : Continuous z) (hzc : ∀ t, c t ≤ z t)
    (t : ℝ≥0) :
    ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |∑ k ∈ Finset.range (gN n t),
          (F (gp n t (k + 1)) (z (gp n t (k + 1))) - F (gp n t k) (z (gp n t k))
            - Ft (gp n t k) (z (gp n t k)) * ((gp n t (k + 1) : ℝ) - gp n t k)
            - Fx (gp n t k) (z (gp n t k)) * (z (gp n t (k + 1)) - z (gp n t k))
            - (1 / 2 : ℝ) * Fxx (gp n t k) (z (gp n t k)) *
                (z (gp n t (k + 1)) - z (gp n t k)) ^ 2)|
        ≤ η * (1 + ∑ k ∈ Finset.range (gN n t), (z (gp n t (k + 1)) - z (gp n t k)) ^ 2) := by sorry
