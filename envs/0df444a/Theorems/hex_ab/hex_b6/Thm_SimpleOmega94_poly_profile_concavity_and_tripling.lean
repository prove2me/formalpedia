-- Prove2me | Theorems.hex_ab.hex_b6.Thm_SimpleOmega94_poly_profile_concavity_and_tripling
-- name    : SimpleOmega94.poly_profile_concavity_and_tripling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:04:34.533791+00:00
-- url     : https://prove2.me/theorems/abb6c736-87e9-5fca-8fe1-a19e669ad5a5
-- title:
--   Concavity, asymptotic slopes, and intercept bounds for polynomial multiplication profiles
-- statement:
--   Let $K$ be an infinite field and let $\varphi$ be a Strassen spectral point on order-$3$ tensors over $K$ with positive wire exponent $d := \theta_3(\varphi) > 0$. Write $P_\varphi(x, y) := \sup_{N \ge 1} \varphi(M(\lfloor Nx \rfloor, \lfloor Ny \rfloor))/N$ for the normalized asymptotic spectral profile of univariate polynomial multiplication, $F_\varphi(t) := P_\varphi(1, t)^{1/d}$, $\sigma_\varphi := \inf_{t > 0} F_\varphi(t)/t$, and $\beta_\varphi := \sup_{t > 0}(F_\varphi(t) - \sigma_\varphi t)/\sigma_\varphi$, and let $\varphi'$ be the mode-swapped spectral point exchanging modes $1$ and $2$. Then:
--
--   1. $P_\varphi$ is strictly positive, positively $1$-homogeneous on $(0, \infty)^2$, and symmetric under swapping modes $0$ and $1$.
--   2. $F_\varphi$ is continuous on $(0, \infty)$ with positive symmetric asymptotic slope $\sigma_{\varphi'} = \sigma_\varphi > 0$.
--   3. The normalized intercepts are nonnegative and satisfy
--
--   $$
--   \beta_\varphi + \beta_{\varphi'} \le 1, \qquad F_\varphi(t) \le \sigma_\varphi(t + \beta_\varphi), \qquad F_\varphi((1+h)t) - F_\varphi(t) \ge h t \sigma_\varphi
--   $$
--
--   for all $t, h > 0$. This packages Step 1 of Theorem 2.2 (filtration concavity and the three-block cut).
-- source:
--   Self-contained proof of ω = 9/4, Section 2, Theorem 2.2 Step 1 (Concavity and slopes)

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem poly_profile_concavity_and_tripling {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    (∀ x y : ℝ, 0 < x → 0 < y → 0 < polyProfileVal φ x y) ∧
    (∀ c x y : ℝ, 0 < c → 0 < x → 0 < y →
      polyProfileVal φ (c * x) (c * y) = c * polyProfileVal φ x y) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      polyProfileVal (permPoint φ (Equiv.swap 1 0)) x y = polyProfileVal φ y x) ∧
    ContinuousOn (polyF φ) (Set.Ioi 0) ∧
    0 < polySlope φ ∧
    polySlope (permPoint φ (Equiv.swap 1 2)) = polySlope φ ∧
    0 ≤ polyIntercept φ ∧
    polyIntercept φ + polyIntercept (permPoint φ (Equiv.swap 1 2)) ≤ 1 ∧
    (∀ t : ℝ, 0 < t → polyF φ t ≤ polySlope φ * (t + polyIntercept φ)) ∧
    (∀ t h : ℝ, 0 < t → 0 < h →
      h * t * polySlope φ ≤ polyF φ ((1 + h) * t) - polyF φ t) := by
  sorry

end SimpleOmega94
