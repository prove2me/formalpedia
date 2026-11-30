-- Prove2me | Theorems.hex_c1.hex_f9.Thm_OpenProblems_QEDM141_claim
-- name    : OpenProblems.QEDM141.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:49.711054+00:00
-- url     : https://prove2.me/theorems/c1f98d9d-b98a-42a4-9740-df0b7d698c8a
-- title:
--   Forced blow-up for the surface quasi-geostrophic equation
-- statement:
--   Consider inviscid SQG on R^2: d_t theta + u.grad theta = f, u = grad^perp (-Delta)^{-1/2} theta, theta(.,0)=0. Decide whether there is f in C_c^infty(R^2 x (0,infty)) whose unique smooth solution on [0,T) satisfies limsup_{t->T} ||grad theta(t)||_{L^infty} = infty for some T < infty. (Variant, not part of the formal Claim: the same for supercritical dissipative SQG, + kappa(-Delta)^{alpha/2} theta with 0<alpha<1; for alpha>=1 smooth forcing gives global regularity.)
-- source:
--   QED open problem QED-M141, https://floration.github.io/QED/#QED-M141

import Mathlib
import Definitions.hex_64.hex_1c.Def_QED_M141

namespace OpenProblems.QEDM141
theorem claim : Claim := by sorry
end OpenProblems.QEDM141
