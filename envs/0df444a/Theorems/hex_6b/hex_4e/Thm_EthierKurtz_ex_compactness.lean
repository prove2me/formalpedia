-- Prove2me | Theorems.hex_6b.hex_4e.Thm_EthierKurtz_ex_compactness
-- name    : EthierKurtz.ex_compactness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:53:40.740589+00:00
-- url     : https://prove2.me/theorems/6b4e88e0-9424-58a0-bb11-4d9b2a2a49d3
-- title:
--   Kolmogorov–Chentsov compactness: fdd convergence to a continuous limit
-- statement:
--   This is a compactness criterion of Kolmogorov–Chentsov type for sequences of $\mathbb R^d$-valued processes, stated in terms of finite-dimensional distributions.
--
--   For each $n\in\mathbb N$ let $(\Omega_n,\mathcal F_n,P_n)$ be a probability space and $X^n=(X^n_t)_{t\ge0}$ a jointly measurable process with values in $\mathbb R^d$. Assume:
--
--   1. all initial laws coincide: $P_n\circ (X^n_0)^{-1}=\mu$ for a fixed probability measure $\mu$ on $\mathbb R^d$;
--   2. there is a constant $K\ge0$, independent of $n$, such that for all $s,t\ge0$ with $|t-s|\le1$,
--   $$
--   \mathbb E_{P_n}\big[\,|X^n_t-X^n_s|^4\,\big]\le K\,|t-s|^2 .
--   $$
--
--   Then there are a strictly increasing sequence $(n_j)$, a probability space $(\Omega',\mathcal F',Q)$ and a jointly measurable process $Y$ on it, all of whose paths $t\mapsto Y_t(\omega)$ are continuous, such that
--   $$
--   \mathbb E_Q\big[|Y_t-Y_s|^4\big]\le K\,(|t-s|+2)^2\,|t-s|^2\qquad(s,t\ge0),
--   $$
--   and the finite-dimensional distributions of $X^{n_j}$ converge weakly to those of $Y$: for every $k$, all times $t_1,\dots,t_k\ge0$ and every bounded continuous $F:(\mathbb R^d)^k\to\mathbb R$,
--   $$
--   \lim_{j\to\infty}\mathbb E_{P_{n_j}}\big[F(X^{n_j}_{t_1},\dots,X^{n_j}_{t_k})\big]=\mathbb E_Q\big[F(Y_{t_1},\dots,Y_{t_k})\big].
--   $$
--
--   This is the tightness step of the existence theory for martingale problems: approximate solutions with uniform fourth-moment increment bounds have a subsequence whose finite-dimensional laws converge to those of a continuous process, which is then identified as a solution.
--
--   **Formalization Note** The limit is constructed on $(\mathbb R^d)^{\mathbb N}$ (coordinates indexed by an enumeration of the nonnegative rationals) with Prokhorov's theorem and the platform's Kolmogorov–Chentsov continuous-modification theorem; the statement only records finite-dimensional convergence, which is what the identification of the limit uses.
-- source:
--   Karatzas–Shreve, Brownian Motion and Stochastic Calculus (2nd ed., 1991), Ch. 2, Theorem 4.10 and Problem 4.11 (Kolmogorov–Chentsov tightness criterion), with Ch. 2 Theorem 2.8 (continuous modification); cf. Ethier–Kurtz, Markov Processes: Characterization and Convergence (1986), Ch. 3, Proposition 10.3 and Ch. 5 Theorem 3.10 (use in the existence proof)

import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz

theorem ex_compactness {d : ℕ} (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ n (s t : ℝ≥0), dist s t ≤ 1 →
      ∫⁻ w, ‖X n t w - X n s w‖ₑ ^ 4 ∂P n ≤ ENNReal.ofReal (K * dist s t ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ Q : Measure Ω', IsProbabilityMeasure Q ∧
        ∃ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
          Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2) ∧ (∀ w, Continuous (fun t => Y t w)) ∧
          (∀ s t : ℝ≥0, ∫⁻ w, ‖Y t w - Y s w‖ₑ ^ 4 ∂Q ≤
            ENNReal.ofReal (K * (dist s t + 2) ^ 2 * dist s t ^ 2)) ∧
          ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
            Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
              (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)) := by sorry

end EthierKurtz
