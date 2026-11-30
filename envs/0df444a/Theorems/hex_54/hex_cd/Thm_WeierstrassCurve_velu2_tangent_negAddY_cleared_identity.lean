-- Prove2me | Theorems.hex_54.hex_cd.Thm_WeierstrassCurve_velu2_tangent_negAddY_cleared_identity
-- name    : WeierstrassCurve.velu2_tangent_negAddY_cleared_identity
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:31:05.255932+00:00
-- url     : https://prove2.me/theorems/54cd4c04-2ad9-5a7f-83b4-5824129f7814
-- title:
--   Cleared ordinate identity for Vélu's order-2 map: tangent case
-- statement:
--   Let $F$ be a field and $W$ a Weierstrass curve over $F$ with coefficients $a_1,a_2,a_3,a_4,a_6$, and let $x_0,y_0,x,y \in F$. Assume that $(x,y)$ and $(x_0,y_0)$ satisfy the affine Weierstrass equation $y^2+a_1xy+a_3y = x^3+a_2x^2+a_4x+a_6$, that $2y_0+a_1x_0+a_3=0$, and that $y \neq W.\mathrm{negY}(x,y) = -y-a_1x-a_3$. Write $\lambda = W.\mathrm{slope}(x,x,y,y)$ for the slope of the tangent at $(x,y)$, which under the last hypothesis equals $(3x^2+2a_2x+a_4-a_1y)/(2y+a_1x+a_3)$, and put $x_A = W.\mathrm{addX}(x,x,\lambda) = \lambda^2+a_1\lambda-a_2-2x$ and $\tilde y_A = W.\mathrm{negAddY}(x,x,y,\lambda) = \lambda(x_A-x)+y$. Then, with $t = \mathrm{veluGx}(x_0,y_0) = 3x_0^2+2a_2x_0+a_4-a_1y_0$,
--   $$(x-x_0)(x_A-x_0)(x-x_A)(y-y_0)-(x-x_0)\bigl[(a_1(x-x_0)+y-y_0)(x_A-x_0)^2-(a_1(x_A-x_0)+\tilde y_A-y_0)(x-x_0)^2\bigr]+t\bigl[(x_A-x_0)(y-y_0)-(x-x_0)(\tilde y_A-y_0)\bigr]=0.$$
--
--   This is the tangent (doubling) companion of the corresponding secant identity: a denominator-cleared polynomial relation on the curve, for a kernel point $(x_0,y_0)$ of order $2$, expressing the alignment of ordinates under Vélu's quotient map associated with that kernel. It is used in the proof of [`WeierstrassCurve.exists_addMonoidHom_coe_eq_veluPointMap2`](thm.html#WeierstrassCurve.exists_addMonoidHom_coe_eq_veluPointMap2), which produces the additive homomorphism realising the order-$2$ Vélu point map.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_WeierstrassCurve_velu2_tangent_negAddY_cleared_identity.lean

import Mathlib
import Definitions.hex_6a.hex_9e.Def_WeierstrassCurve_Velu

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

theorem WeierstrassCurve.velu2_tangent_negAddY_cleared_identity
    {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F} {x₀ y₀ x y : F}
    (hP : W.toAffine.Equation x y) (hQ : W.toAffine.Equation x₀ y₀)
    (hord : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0) (hy : y ≠ W.toAffine.negY x y) :
    (x - x₀) * (W.toAffine.addX x x (W.toAffine.slope x x y y) - x₀)
          * (x - W.toAffine.addX x x (W.toAffine.slope x x y y)) * (y - y₀)
        - (x - x₀)
          * ((W.a₁ * (x - x₀) + y - y₀)
                * (W.toAffine.addX x x (W.toAffine.slope x x y y) - x₀) ^ 2
              - (W.a₁ * (W.toAffine.addX x x (W.toAffine.slope x x y y) - x₀)
                    + W.toAffine.negAddY x x y (W.toAffine.slope x x y y) - y₀)
                * (x - x₀) ^ 2)
        + W.veluGx x₀ y₀
          * ((W.toAffine.addX x x (W.toAffine.slope x x y y) - x₀) * (y - y₀)
              - (x - x₀) * (W.toAffine.negAddY x x y (W.toAffine.slope x x y y) - y₀))
      = 0 := by sorry
