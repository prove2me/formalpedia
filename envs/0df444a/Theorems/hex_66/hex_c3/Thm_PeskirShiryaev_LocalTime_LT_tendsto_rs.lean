-- Prove2me | Theorems.hex_66.hex_c3.Thm_PeskirShiryaev_LocalTime_LT_tendsto_rs
-- name    : PeskirShiryaev.LocalTime.LT.tendsto_rs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:54.040768+00:00
-- url     : https://prove2.me/theorems/66c3738b-b912-41b1-9a52-7a8cbcaa7f13
-- title:
--   Riemann–Stieltjes sums converge to the Lebesgue–Stieltjes integral
-- statement:
--   Let $f$ be a continuous nondecreasing right-continuous function on $\mathbb R$ (a Stieltjes function) and $g:\mathbb R_{\ge0}\to\mathbb R$ continuous. For $t\ge0$ and the dyadic partition $t^n_k=\min(k2^{-n},t)$, $k\le N_n=\lceil 2^nt\rceil$,
--
--   $$
--   \sum_{k<N_n}g(t^n_k)\,\big(f(t^n_{k+1})-f(t^n_k)\big)\xrightarrow[n\to\infty]{}\int_{(0,t]}g\,df .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.tendsto_rs 
    (f : StieltjesFunction ℝ) (hf : Continuous f) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) (t : ℝ≥0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (gN n t),
        g (gp n t k) * (f (gp n t (k + 1)) - f (gp n t k))) atTop
      (𝓝 (∫ s in Set.Ioc 0 (t : ℝ), g s.toNNReal ∂f.measure)) := by sorry
