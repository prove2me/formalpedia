-- Prove2me | Theorems.hex_5a.hex_ce.Thm_FrozenGapTwistXYZ_closure_iff
-- name    : FrozenGapTwistXYZ.closure_iff
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T07:08:26.643661+00:00
-- url     : https://prove2.me/theorems/5acee8d6-42b0-50bb-9b9c-6a60fdc0e49e
-- title:
--   Closure criterion for a three-block affine macro word XYZ
-- statement:
--   Let $A,D$ be coprime integers with $D-A$ coprime to $\Phi=D^2+DA+A^2$. Then $D^3-A^3$ divides $A^2b_X+ADb_Y+D^2b_Z$ if and only if $D-A\mid b_X+b_Y+b_Z$ and $\Phi\mid A(b_Y-b_X)+D(b_Z-b_X)$. This is the integrality condition for the composite $(A^3x+A^2b_X+ADb_Y+D^2b_Z)/D^3$ of three affine blocks to have an integer fixed point, split along $D^3-A^3=(D-A)\Phi$.
-- source:
--   Collatz frozen-gap project (private), carry-spread obstruction for equal-clock affine blocks.

import Mathlib

namespace FrozenGapTwistXYZ
theorem closure_iff (A D bX bY bZ : ℤ) (h : IsCoprime A D)
    (h3 : IsCoprime (D - A) (D ^ 2 + D * A + A ^ 2)) :
    (D ^ 3 - A ^ 3) ∣ A ^ 2 * bX + A * D * bY + D ^ 2 * bZ ↔
      ((D - A) ∣ bX + bY + bZ ∧
        (D ^ 2 + D * A + A ^ 2) ∣ A * (bY - bX) + D * (bZ - bX)) := by sorry
end FrozenGapTwistXYZ
