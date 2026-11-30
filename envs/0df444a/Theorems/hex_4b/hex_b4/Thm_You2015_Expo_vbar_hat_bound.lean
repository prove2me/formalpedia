-- Prove2me | Theorems.hex_4b.hex_b4.Thm_You2015_Expo_vbar_hat_bound
-- name    : You2015.Expo.vbar_hat_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:56:12.306083+00:00
-- url     : https://prove2.me/theorems/4bb493e7-2311-513c-b18d-3dd38f24b3c8
-- title:
--   Bound (4.54)–(4.56) on the majorant of $\mathbb E\bar V$: $\le (H_1+\tau H_2)\int_{z-2\tau}^z \mathbb E|x|^2$
-- statement:
--   This is the chain (4.54)–(4.56) of the proof of Theorem 4.2, stated for the measurable majorant of the integrand of the functional $\bar V$ in (4.7).
--
--   Let Assumptions 2.1 and 2.2 hold, let $\lambda_1>0$, $\theta = K_3^2/\lambda_1$, and let $0<\tau\le 1/(4K_3)$. Let $x$ be a solution of (2.1). Write $a(v)=\mathbb E|x(v)|^2$, $e(v)=\mathbb E|x(v)-x(\delta_v)|^2$ and $k = 2\tau(K_1^2+2K_3^2)+K_2^2$. Then for every $z\ge 2\tau$,
--
--   $$
--   \theta\int_{z-\tau}^{z}\int_s^z\big(k\,a(v) + 4\tau K_3^2\,e(v)\big)\,dv\,ds \le (H_1+\tau H_2)\int_{z-2\tau}^{z} a(y)\,dy,
--   $$
--
--   with $H_1 = \theta\tau(2\tau(K_1^2+2K_3^2)+K_2^2) + \frac{24\theta\tau^4K_3^4}{1-6\tau^2K_3^2}$ (the corrected value) and $H_2 = \frac{12\theta\tau^2K_3^2(\tau K_1^2+K_2^2)}{1-6\tau^2K_3^2}$ as in (4.5).
--
--   By Assumptions 2.1 and 2.2, $\tau|f(x(v),r(v),v)+u(x(\delta_v),r(v),v)|^2 + |g(x(v),r(v),v)|^2 \le k|x(v)|^2 + 4\tau K_3^2|x(v)-x(\delta_v)|^2$, so the left-hand side dominates $\mathbb E\bar V(\hat x_z,\hat r_z,z)$; the statement therefore implies (4.11) and is the form used in the weighted estimate (4.14). The derivation substitutes (3.21) for $e(v)$.
--
--   **Formalization Note** Expectations and time integrals are lower Lebesgue integrals in $[0,\infty]$; for $v\ge0$, $a(v)$ and $e(v)$ are evaluated at `v.toNNReal`.
-- source:
--   You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015, https://doi.org/10.1137/140985779, proof of Theorem 4.2, (4.9)-(4.11), p. 918-919

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_d4.hex_83.Def_You2015_Expo_Constants

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo

theorem vbar_hat_bound
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (lam₁ : ℝ) (hl1 : 0 < lam₁)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ z : ℝ≥0, 2 * τ ≤ z →
      ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z, ∫⁻ v in Set.Icc s (z : ℝ),
          (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
            + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
              ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P)
        ≤ ENNReal.ofReal (H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ)
          * ∫⁻ y in Set.Icc ((z : ℝ) - 2 * τ) z, ∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P := by sorry

end You2015.Expo
