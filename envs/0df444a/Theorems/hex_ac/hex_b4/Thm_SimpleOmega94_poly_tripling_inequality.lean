-- Prove2me | Theorems.hex_ac.hex_b4.Thm_SimpleOmega94_poly_tripling_inequality
-- name    : SimpleOmega94.poly_tripling_inequality
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:44:49.838621+00:00
-- url     : https://prove2.me/theorems/acb490b3-a01c-51a4-b096-266ab6588722
-- title:
--   The tripling inequality, three-block cut ($\omega = 9/4$, Step 1d)
-- statement:
--   For all $t>0$ and $h>0$,
--
--   $$F_\varphi((1+h)t)-F_\varphi(t)\ \ge\ h\,t\,\sigma_\varphi.$$
--
--   This is the three-block cut (tripling inequality) of the $\omega\le 9/4$ development.
-- source:
--   Sub-conjunction of SimpleOmega94.poly_profile_concavity_and_tripling (https://prove2.me/theorems/abb6c736-87e9-5fca-8fe1-a19e669ad5a5); self-contained proof of ω = 9/4, Section 2, Theorem 2.2 Step 1 (Concavity and slopes).

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem poly_tripling_inequality {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    ∀ t h : ℝ, 0 < t → 0 < h →
      h * t * polySlope φ ≤ polyF φ ((1 + h) * t) - polyF φ t := by sorry

end SimpleOmega94
