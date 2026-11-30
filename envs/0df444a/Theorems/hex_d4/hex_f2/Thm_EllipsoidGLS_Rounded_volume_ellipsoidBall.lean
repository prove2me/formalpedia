-- Prove2me | Theorems.hex_d4.hex_f2.Thm_EllipsoidGLS_Rounded_volume_ellipsoidBall
-- name    : EllipsoidGLS.Rounded.volume_ellipsoidBall
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:03.384739+00:00
-- url     : https://prove2.me/theorems/d4f23a80-48dc-4ebf-bb85-fcf3567d8aad
-- title:
--   Volume of a Euclidean ball: $\mu(S(z,\rho))=\rho^nV_n$
-- statement:
--   Let $n\ge1$, $z\in\mathbb R^n$ and $\rho>0$, and let $V_n$ be the Lebesgue measure of the Euclidean unit ball of $\mathbb R^n$. Then $V_n>0$ and the closed Euclidean ball $S(z,\rho)=\{x:\|x-z\|\le\rho\}$ has volume
--
--   $$\mu\bigl(S(z,\rho)\bigr)=\rho^n V_n .$$
--
--   This is the equality $\mu(E_0)=R^nV_n$ of (32), applied to $E_0=S(a_0,R)$, and it is also used to compare the volume of small balls inside $K$ with the volume of the final ellipsoid $E_N$.
--
--   **Formalization Note** The ball is the platform's `LinearOptimization.ellipsoidBall z ρ` $=E(z,\rho^2I)$, $V_n$ is `unitBallVol n` (a real number, the `toReal` of the volume of the unit ball), and the norm is Euclidean.
-- source:
--   Grötschel–Lovász–Schrijver, Combinatorica 1 (1981) 169–197, https://doi.org/10.1007/bf02579273, (32), p. 176: μ(E_0) = R^n V_n, where V_n is the volume of the n-dimensional unit ball.

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

namespace EllipsoidGLS.Rounded

open Matrix

theorem volume_ellipsoidBall {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < unitBallVol n ∧
      MeasureTheory.volume (LinearOptimization.ellipsoidBall z ρ) =
        ENNReal.ofReal (ρ ^ n * unitBallVol n) := by sorry

end EllipsoidGLS.Rounded
