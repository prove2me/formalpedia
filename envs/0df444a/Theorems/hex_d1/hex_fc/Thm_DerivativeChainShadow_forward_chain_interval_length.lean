-- Prove2me | Theorems.hex_d1.hex_fc.Thm_DerivativeChainShadow_forward_chain_interval_length
-- name    : DerivativeChainShadow.forward_chain_interval_length
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:42:11.452558+00:00
-- url     : https://prove2.me/theorems/d1fc141a-177f-58a8-be8e-16be759cd6cd
-- title:
--   Length of a forward path with half-slopes in an interval
-- statement:
--   Let $z_0,\dots,z_n\in\mathbb C$ and let $e$ be a unit complex number. Put $v_i=e(z_{i+1}-z_i)$ and assume $\operatorname{Re}v_i\ge0$ for all $i$ (a *forward* path). Let $L=\sum_i|v_i|$ and, when $v_i\ne0$, $q_i=\dfrac{\operatorname{Im}v_i}{|v_i|+\operatorname{Re}v_i}$, the tangent of half the edge angle.
--
--   **Claim.** If $a\le q_i\le b$ for every nonzero edge, with $a\le b$ and $b-a<2$, then
--   $$L\le\frac{1+(b-a)^2/4}{1-(b-a)^2/4}\,|z_n-z_0| .$$
-- source:
--   Derivative-chain formalization, Lean module ForwardHalfAngleCorollaries (October 2026).

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem DerivativeChainShadow.forward_chain_interval_length {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (a b : ℝ)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (ha : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → a ≤ (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re))
    (hb : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) ≤ b)
    (hab : a ≤ b) (hw : b - a < 2) :
    DerivativeChainPrivate.chainCost z ≤
      ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * ‖z (Fin.last n) - z 0‖ := by sorry
