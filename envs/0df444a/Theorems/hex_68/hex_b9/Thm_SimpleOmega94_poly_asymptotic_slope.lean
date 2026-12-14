-- Prove2me | Theorems.hex_68.hex_b9.Thm_SimpleOmega94_poly_asymptotic_slope
-- name    : SimpleOmega94.poly_asymptotic_slope
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:44:48.509756+00:00
-- url     : https://prove2.me/theorems/68b983ac-20ab-5568-b1a2-22d6ecd10797
-- title:
--   Continuity and asymptotic slope of the reparametrized profile ($\omega = 9/4$, Step 1b)
-- statement:
--   Let $F_\varphi(t)=P_\varphi(1,t)^{1/\theta_3(\varphi)}$ and $\sigma_\varphi=\inf_{t>0}F_\varphi(t)/t$. Then:
--
--   1. $F_\varphi$ is continuous on $(0,\infty)$;
--   2. $\sigma_\varphi>0$;
--   3. $\sigma_{\varphi^{(12)}}=\sigma_\varphi$, where $\varphi^{(12)}$ is the pushforward of $\varphi$ along the mode swap $1\leftrightarrow 2$.
-- source:
--   Sub-conjunction of SimpleOmega94.poly_profile_concavity_and_tripling (https://prove2.me/theorems/abb6c736-87e9-5fca-8fe1-a19e669ad5a5); self-contained proof of ω = 9/4, Section 2, Theorem 2.2 Step 1 (Concavity and slopes).

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem poly_asymptotic_slope {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    ContinuousOn (polyF φ) (Set.Ioi 0) ∧
    0 < polySlope φ ∧
    polySlope (permPoint φ (Equiv.swap 1 2)) = polySlope φ := by sorry

end SimpleOmega94
