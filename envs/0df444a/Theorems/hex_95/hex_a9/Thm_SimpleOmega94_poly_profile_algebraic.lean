-- Prove2me | Theorems.hex_95.hex_a9.Thm_SimpleOmega94_poly_profile_algebraic
-- name    : SimpleOmega94.poly_profile_algebraic
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:44:43.315215+00:00
-- url     : https://prove2.me/theorems/95a977f7-8460-5927-a1c9-5803ad396869
-- title:
--   Algebraic structure of the polynomial-multiplication spectral profile ($\omega = 9/4$, Step 1a)
-- statement:
--   Let $K$ be an infinite field, $\varphi$ a Strassen spectral point on order-3 tensors over $K$ with $\theta_3(\varphi)>0$, and $M(a,b)$ the univariate polynomial multiplication tensor of degrees $<a$ and $<b$. The normalized profile
--
--   $$P_\varphi(x,y)=\sup_{N\ge 1}\frac{\varphi(M(\lfloor Nx\rfloor,\lfloor Ny\rfloor))}{N}$$
--
--
--   satisfies:
--
--   1. $P_\varphi(x,y)>0$ for all $x,y>0$;
--   2. $P_\varphi(cx,cy)=c\,P_\varphi(x,y)$ for all $c,x,y>0$;
--   3. $P_{\varphi^{(01)}}(x,y)=P_\varphi(y,x)$ for all $x,y>0$, where $\varphi^{(01)}$ is the pushforward of $\varphi$ along the mode swap $0\leftrightarrow 1$.
-- source:
--   Sub-conjunction of SimpleOmega94.poly_profile_concavity_and_tripling (https://prove2.me/theorems/abb6c736-87e9-5fca-8fe1-a19e669ad5a5); self-contained proof of ω = 9/4, Section 2, Theorem 2.2 Step 1 (Concavity and slopes).

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem poly_profile_algebraic {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    (∀ x y : ℝ, 0 < x → 0 < y → 0 < polyProfileVal φ x y) ∧
    (∀ c x y : ℝ, 0 < c → 0 < x → 0 < y →
      polyProfileVal φ (c * x) (c * y) = c * polyProfileVal φ x y) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      polyProfileVal (permPoint φ (Equiv.swap 1 0)) x y = polyProfileVal φ y x) := by sorry

end SimpleOmega94
