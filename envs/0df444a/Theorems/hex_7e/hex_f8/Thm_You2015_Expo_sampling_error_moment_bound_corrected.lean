-- Prove2me | Theorems.hex_7e.hex_f8.Thm_You2015_Expo_sampling_error_moment_bound_corrected
-- name    : You2015.Expo.sampling_error_moment_bound_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:18:00.193982+00:00
-- url     : https://prove2.me/theorems/7ef8c02f-6ef1-5b34-b981-2c9b5ad9437f
-- title:
--   Eq. (3.21) (integral delimited): sampling error bounded by the second moment
-- statement:
--   This is equation (3.21) of the paper, with the integral explicitly delimited. It bounds the mean-square sampling error by the second moment of the state.
--
--   Let Assumptions 2.1 and 2.2 hold, and let $0<\tau\le 1/(4K_3)$, so that $6\tau^2K_3^2\le 3/8<1$. Let $x$ be a solution of (2.1) with initial data $x_0,r_0$, and let $\delta_s=[s/\tau]\tau$ be the last observation time before $s$. Then for every $s\ge0$,
--
--   $$
--   \mathbb E|x(s)-x(\delta_s)|^2 \le \frac{3(\tau K_1^2+K_2^2)}{1-6\tau^2K_3^2}\int_{\delta_s}^{s}\mathbb E|x(z)|^2\,dz + \frac{6\tau^2K_3^2}{1-6\tau^2K_3^2}\,\mathbb E|x(s)|^2 .
--   $$
--
--   It converts the sampling error, which involves the path on a whole observation interval, into moments of the state. This is what lets the functional $\bar V$ of (4.7) be bounded in (4.11).
--
--   **Formalization Note** This restates the milestone `You2015.Expo.sampling_error_moment_bound` with parentheses around the integral $\int_{\delta_s}^s\mathbb E|x(z)|^2dz$. In the milestone's Lean statement the binder `∫⁻ z in …,` has no closing `∂`, so its body extends over the following `+ …·E|x(s)|^2` term. That statement therefore asserts the different inequality $\mathbb E|x(s)-x(\delta_s)|^2\le A\int_{\delta_s}^s(\mathbb E|x(z)|^2+B\,\mathbb E|x(s)|^2)\,dz$, which is false in general. Expectations and time integrals are lower Lebesgue integrals in $[0,\infty]$.
-- source:
--   You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015, https://doi.org/10.1137/140985779, proof of Theorem 3.3, eq. (3.21), p. 912

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo

theorem sampling_error_moment_bound_corrected
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ s : ℝ≥0, ∫⁻ ω, ‖x s ω - x (You2015.Shared.delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * (∫⁻ z in Set.Icc (You2015.Shared.delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P)
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P := by sorry

end You2015.Expo
