-- Prove2me | Theorems.hex_b1.hex_3d.Thm_SharedBregman20261210_forced_interior_contact
-- name    : SharedBregman20261210.forced_interior_contact
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:33:55.97649+00:00
-- url     : https://prove2.me/theorems/b13d0a41-7846-5f35-b80b-af32113a5a39
-- title:
--   An interior worst state forces the unique one-scale tangent parameters
-- statement:
--   Let $A_-\le A_+$ be finite positive entropy-mixture curvatures on $[0,1)$, and let $B(u)=\lambda/(1-u)$ with $\lambda>0$. Suppose $r=(A_+-A_-)/(2(M+B))$ attains its maximum $R_*$ at $u_*\in(0,1)$, where $M=(A_-+A_+)/2$. If a one-scale profile $v=p/(1-cu)$ attains $R_*$, it must have
--   $$
--   p=\frac{M(u_*)^2}{M(u_*)+u_*M'(u_*)},
--   \qquad c=\frac{M'(u_*)}{M(u_*)+u_*M'(u_*)}.
--   $$
--   This isolates the necessary contact condition used in the shared-geometry criterion.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3, shared geometry with one entropy scale. Author proof note, Section 2.1 (10 December 2026).

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.forced_interior_contact
    (lower upper : Mixture) (penalty u : ℝ) (hpenalty : 0 < penalty)
    (ho : envelopesOrdered lower upper)
    (hu : worstInterior (mixtureSpread lower upper penalty) u)
    (p c : ℝ)
    (hv : validSingleScale lower.curvature upper.curvature (entropyPenalty penalty)
      (mixtureSpread lower upper penalty u) p c) :
    (p, c) = tangentParameters lower upper u := by sorry
