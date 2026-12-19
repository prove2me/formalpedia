-- Prove2me | Theorems.hex_c9.hex_f7.Thm_DerivativeChainPhaseLock_rectangle_history_actual
-- name    : DerivativeChainPhaseLock.rectangle_history_actual
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:29.331208+00:00
-- url     : https://prove2.me/theorems/c9f7370f-9ea4-4dae-a266-57ae6dcf5902
-- title:
--   Explicit complete histories for the rectangle polynomial
-- statement:
--   Let $x,y,b$ be real numbers with $b^2=x^2-y^2$, and let the four source slots be $x\pm iy$ and $-x\pm iy$. For the two right-hand slots choose the history $0,b/\sqrt3,b,x\pm iy$; for the two left-hand slots choose $0,-b/\sqrt3,-b,-x\pm iy$. Each is a complete actual ordinary derivative-root history of the monic polynomial with those four slots. No sign or normalization hypothesis beyond the displayed square identity is required, and repeated source slots are allowed.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/RectangleGeometry.lean, lines 66-97, SHA-256 3c951a99d41e3720c5be89b18c5fb552a210a6e7344b6e05bf56d3d55c1fe15f. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_d2.hex_23.Def_DerivativeChainAnalytic_RectangleGeometry
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.rectangle_history_actual (x y b : ℝ) (hb : b^2=x^2-y^2) (k : Fin 4) :
    IsChain (rectangleRoots x y) (rectangleHistory x y b k) := by sorry
