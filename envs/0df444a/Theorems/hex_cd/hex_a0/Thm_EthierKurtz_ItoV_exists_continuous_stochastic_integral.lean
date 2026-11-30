-- Prove2me | Theorems.hex_cd.hex_a0.Thm_EthierKurtz_ItoV_exists_continuous_stochastic_integral
-- name    : EthierKurtz.ItoV.exists_continuous_stochastic_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:35.029074+00:00
-- url     : https://prove2.me/theorems/cda03ae0-c22c-5519-8598-32dde91e4f2d
-- title:
--   Continuous stochastic integral as a limit in probability of left Riemann sums
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a complete probability space with a filtration $(\mathcal F_t)_{t\ge 0}$ whose initial $\sigma$-algebra $\mathcal F_0$ contains every $P$-null set. Let $M$ be a real process with continuous paths, adapted to $(\mathcal F_t)$, which is a local martingale in the sense of Ethier and Kurtz: there are stopping times $\tau_n$ increasing to $\infty$ almost surely such that every stopped process $M^{\tau_n}$ is a martingale. Let $H$ be a real adapted process with continuous paths.
--
--   Then there is a process $J$ with continuous paths, adapted to $(\mathcal F_t)$, such that for every time $s\ge 0$ the left Riemann sums along the uniform partition of $[0,s]$ into $n$ cells converge in probability:
--
--   $$
--   \sum_{k=0}^{n-1} H\Big(\frac{ks}{n}\Big)\Big(M\Big(\frac{(k+1)s}{n}\Big)-M\Big(\frac{ks}{n}\Big)\Big)\ \xrightarrow[n\to\infty]{\ P\ }\ J(s).
--   $$
--
--   The process $J$ is the continuous adapted version of the Itô integral $\int_0^{\cdot} H\,dM$. It supplies the martingale terms of the change of variables formula (Ethier and Kurtz, Chapter 5, Theorem 2.9) without any Brownian driver, square-integrability of $M$, or boundedness of $H$.
--
--   **Formalization Note** Convergence holds along all $n\to\infty$, not only along dyadic $n$. The local martingale hypothesis is `EthierKurtz.IsSourceLocalMartingale`; adaptedness means that each $H(t)$ and $J(t)$ is $\mathcal F_t$-measurable. Continuity of $J$ holds for every sample path.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5); cf. Revuz & Yor, Continuous Martingales and Brownian Motion, 3rd ed., Ch. IV, Sec. 2 (Riemann sums converge in probability to the stochastic integral for continuous adapted integrands).

import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.exists_continuous_stochastic_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (M H : ℝ≥0 → Ω → ℝ) (hMc : ∀ ω, Continuous (fun t => M t ω)) (hMa : Adapted ℱ M)
    (hMl : EthierKurtz.IsSourceLocalMartingale P ℱ M)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (hHa : Adapted ℱ H) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧ Adapted ℱ J ∧
      ∀ s : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range n,
        H ((k : ℝ≥0) * s / n) ω * (M (((k : ℝ≥0) + 1) * s / n) ω - M ((k : ℝ≥0) * s / n) ω))
        atTop (J s) := by sorry
