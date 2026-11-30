-- Prove2me | Theorems.hex_4f.hex_0e.Thm_EthierKurtz_process_fdd_compactness
-- name    : EthierKurtz.process_fdd_compactness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:09:41.193739+00:00
-- url     : https://prove2.me/theorems/4f0e528a-cb22-4338-83a7-c665911cd17f
-- title:
--   Compactness of finite-dimensional distributions for stochastically equicontinuous processes
-- statement:
--   Let $X^n=(X^n_t)_{t\ge0}$, $n\in\mathbb N$, be jointly measurable $\mathbb R^d$-valued processes on probability spaces $(\Omega_n,P_n)$. Assume that on every bounded time interval the one-dimensional marginals are uniformly tight and the processes are uniformly continuous in probability: for all $T\ge0$ and $\varepsilon>0$,
--   1. there is $R$ with $P_n(|X^n_t|>R)\le\varepsilon$ for all $n$ and all $t\le T$;
--   2. there is $\delta>0$ with $P_n(|X^n_t-X^n_s|>\varepsilon)\le\varepsilon$ for all $n$ and all $s,t\le T$ with $|t-s|\le\delta$.
--
--   Then there are a subsequence $(n_k)$, a probability space $(\Omega',Q)$ and a jointly measurable process $Y$ on it such that all finite-dimensional distributions converge weakly: for every $k$, every $t_1,\dots,t_k\ge0$ and every bounded continuous $F:(\mathbb R^d)^k\to\mathbb R$,
--   $$\lim_{j\to\infty}E_{P_{n_j}}\big[F(X^{n_j}_{t_1},\dots,X^{n_j}_{t_k})\big]=E_Q\big[F(Y_{t_1},\dots,Y_{t_k})\big].$$
--
--   This is the compactness step used to construct solutions of martingale problems as limits of approximations without any path regularity: a diagonal argument with Prokhorov's theorem on the dyadic times, the Kolmogorov extension theorem, and a jointly measurable modification of the stochastically continuous limit.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence, Chapter 3, Theorem 7.8 (fdd convergence) and Chapter 4, Section 5 (existence by approximation); J. L. Doob, Stochastic Processes (1953), Ch. II, Theorem 2.6 (measurable modification of a process continuous in probability)

import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

theorem EthierKurtz.process_fdd_compactness {d : ℕ} (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (htight : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) := by sorry
