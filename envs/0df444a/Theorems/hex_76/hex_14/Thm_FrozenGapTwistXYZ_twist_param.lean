-- Prove2me | Theorems.hex_76.hex_14.Thm_FrozenGapTwistXYZ_twist_param
-- name    : FrozenGapTwistXYZ.twist_param
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T07:08:20.787267+00:00
-- url     : https://prove2.me/theorems/7614ffe6-d99d-5917-ba39-1dbfb01a2070
-- title:
--   Integer solutions of the period-three twist congruence
-- statement:
--   Let $A,D$ be coprime integers and $\Phi=D^2+DA+A^2$. For integers $u,w$: $Au+Dw$ is a multiple of $\Phi$ if and only if $u=tA+Dr$ and $w=tD+A(t-r)$ for some integers $t,r$. For a cyclic macro word $XYZ$ of three affine blocks with common slope $A$ and denominator $D$, $u=B_Y-B_X$ and $w=B_Z-B_X$ are intercept differences, and the condition $\Phi\mid Au+Dw$ is the $\Phi_3$-part of closure.
-- source:
--   Collatz frozen-gap project (private), carry-spread obstruction for equal-clock affine blocks.

import Mathlib

namespace FrozenGapTwistXYZ
theorem twist_param (A D u w : ℤ) (h : IsCoprime A D) :
    (∃ t, A * u + D * w = t * (D ^ 2 + D * A + A ^ 2)) ↔
      ∃ t r, u = t * A + D * r ∧ w = t * D + A * (t - r) := by sorry
end FrozenGapTwistXYZ
