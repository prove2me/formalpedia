-- Prove2me | Theorems.hex_d6.hex_2d.Thm_SimpleOmega94_k3_telescoping_bound
-- name    : SimpleOmega94.k3_telescoping_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:05:05.038566+00:00
-- url     : https://prove2.me/theorems/d62de287-4d43-5958-8364-5d4fc3492f76
-- title:
--   Spectral triangle perimeter bound $\theta_1 + \theta_2 + \theta_3 \le \frac{9}{4}$
-- statement:
--   Let $K$ be an infinite field and let $\varphi$ be any point in Strassen's asymptotic spectrum of order-$3$ tensors over $K$, with wire exponents $\theta_1(\varphi), \theta_2(\varphi), \theta_3(\varphi) \in [0, 1]$ defined by $\varphi(\langle n, m, p \rangle) = n^{\theta_1(\varphi)} m^{\theta_2(\varphi)} p^{\theta_3(\varphi)}$. Then the spectral triangle perimeter satisfies
--
--   $$
--   \theta_1(\varphi) + \theta_2(\varphi) + \theta_3(\varphi) \le \frac{9}{4}.
--   $$
--
--   This is the $k = 3$ case of Theorem 2.2 (the $k$-star lower bound $D \ge \sum a_i - H_3 \ge \frac{8}{9}\sum a_i$), which together with Strassen's duality immediately yields $\omega_K \le \frac{9}{4}$.
-- source:
--   Self-contained proof of ω = 9/4, Section 2, Theorem 2.2 (k = 3 case)

import Definitions.hex_9c.hex_8d.Def_mme_tensor_bridge

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem k3_telescoping_bound (K : Type u) [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K)) :
    (MME.mmTensorData K).θ₁ φ + (MME.mmTensorData K).θ₂ φ + (MME.mmTensorData K).θ₃ φ ≤ 9 / 4 := by
  sorry

end SimpleOmega94
