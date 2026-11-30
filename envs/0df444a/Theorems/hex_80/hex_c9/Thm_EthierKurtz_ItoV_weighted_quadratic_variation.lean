-- Prove2me | Theorems.hex_80.hex_c9.Thm_EthierKurtz_ItoV_weighted_quadratic_variation
-- name    : EthierKurtz.ItoV.weighted_quadratic_variation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:35.092+00:00
-- url     : https://prove2.me/theorems/80c9d021-230f-499f-983a-d8d09b5408f4
-- title:
--   Weighted quadratic variation sums converge to a Stieltjes integral against the bracket
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and let $N,Q,G$ be real processes such that every $N(t)$, $Q(t)$ and $G(t)$ is measurable, $G$ has continuous paths and $Q(0)=0$. Assume that for every $s\ge 0$
--
--   $$
--   \sum_{k=0}^{n-1}\Big(N\Big(\frac{(k+1)s}{n}\Big)-N\Big(\frac{ks}{n}\Big)\Big)^2\ \xrightarrow[n\to\infty]{\ P\ }\ Q(s).
--   $$
--
--   Fix $t\ge 0$ and suppose that for every sample point the left Stieltjes sums $\sum_{k<2^n} G(kt/2^n)\big(Q((k+1)t/2^n)-Q(kt/2^n)\big)$ converge to $L(t)$, so that $L(t)=\int_0^t G\,dQ$ pathwise. Then
--
--   $$
--   \sum_{k=0}^{2^n-1} G\Big(\frac{kt}{2^n}\Big)\Big(N\Big(\frac{(k+1)t}{2^n}\Big)-N\Big(\frac{kt}{2^n}\Big)\Big)^2\ \xrightarrow[n\to\infty]{\ P\ }\ L(t).
--   $$
--
--   This is the step that converts the second-order terms of a Taylor expansion along a partition into integrals against the quadratic variation; applied to $N=M_i\pm M_j$ and polarized, it identifies the limit of $\sum_k f_{x_ix_j}\,\Delta M_i\,\Delta M_j$ with $\int f_{x_ix_j}\,d\langle M_i,M_j\rangle$.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5) (passage from second-order Taylor terms to integrals against the quadratic covariation); cf. the proof of Itô's formula in Revuz & Yor, 3rd ed., Ch. IV, Theorem (3.3).

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.weighted_quadratic_variation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N Q G L : ℝ≥0 → Ω → ℝ)
    (hNm : ∀ t, Measurable (N t)) (hGc : ∀ ω, Continuous (fun s => G s ω))
    (hGm : ∀ t, Measurable (G t)) (hQm : ∀ t, Measurable (Q t)) (hQ0 : ∀ ω, Q 0 ω = 0)
    (hqv : ∀ s : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range n,
      (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2) atTop (Q s))
    (t : ℝ≥0)
    (hL : ∀ ω, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
      G ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω *
        (Q (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω - Q ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω))
      atTop (𝓝 (L t ω))) :
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range (2 ^ n),
      G ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω *
        (N (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω -
          N ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω) ^ 2) atTop (L t) := by sorry
