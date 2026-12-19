-- Prove2me | Theorems.hex_76.hex_da.Thm_DerivativeChainShadow_forward_chain_half_angle_identity
-- name    : DerivativeChainShadow.forward_chain_half_angle_identity
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:41:08.683731+00:00
-- url     : https://prove2.me/theorems/76daef2a-ddc7-5bb9-a6a0-9836ed0ac64e
-- title:
--   Half-angle identity for the length of a forward path
-- statement:
--   Let $z_0,\dots,z_n\in\mathbb C$ and let $e$ be a unit complex number. Put $v_i=e(z_{i+1}-z_i)$ and assume $\operatorname{Re}v_i\ge0$ for all $i$ (a *forward* path). Let $L=\sum_i|v_i|$ and, when $v_i\ne0$, $q_i=\dfrac{\operatorname{Im}v_i}{|v_i|+\operatorname{Re}v_i}$, the tangent of half the edge angle. Set $q_i=0$ if $v_i=0$, and $w_i=|v_i|+\operatorname{Re}v_i$.
--
--   **Claim.**
--   $$L^2=|z_n-z_0|^2+\frac12\sum_{i,j}w_iw_j(q_i-q_j)^2 .$$
-- source:
--   Derivative-chain formalization, Lean module ForwardChainHalfAngle (October 2026).

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem DerivativeChainShadow.forward_chain_half_angle_identity {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1)
    (hforward : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re) :
    (DerivativeChainPrivate.chainCost z)^2 =
      ‖z (Fin.last n) - z 0‖^2 + (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2 := by sorry
