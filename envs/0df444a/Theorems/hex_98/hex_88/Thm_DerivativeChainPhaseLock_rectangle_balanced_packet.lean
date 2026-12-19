-- Prove2me | Theorems.hex_98.hex_88.Thm_DerivativeChainPhaseLock_rectangle_balanced_packet
-- name    : DerivativeChainPhaseLock.rectangle_balanced_packet
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:36.037377+00:00
-- url     : https://prove2.me/theorems/9888608e-03c2-4683-a688-4592c3b18812
-- title:
--   Four balanced rectangle histories with cost at most five quarters
-- statement:
--   Let $0\le y\le x$ and $x^2+y^2=1$. The monic polynomial with four source slots $x\pm iy,-x\pm iy$ has degree four and all roots in the closed unit disk. Put $b=\sqrt{x^2-y^2}$. There is a probability law assigning weight $1/4$ to each explicit history $0,\pm b/\sqrt3,\pm b,\pm x\pm iy$, with the consistent signs prescribed by its source endpoint. Every history visits all four actual ordinary derivative rows and ends at its corresponding source slot. Each has total length at most $5/4$, the endpoint mean is zero, and
--
--   $$\operatorname{Var}_{\mathrm{end}}=1,\qquad\mathbb E[\operatorname{length}^2]\le25/16.$$
--
--   Coincident slots and boundary values satisfying the hypotheses are included.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/RectanglePacket.lean, lines 82-133, SHA-256 0ed8afa962e25c6cac239e77ad75bbd6896acd5ec2379fb726f80fa779cb4d1c. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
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
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.rectangle_balanced_packet (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxy : x^2+y^2=1) :
    (fromRoots (rectangleRoots x y)).Monic ∧
    (fromRoots (rectangleRoots x y)).natDegree=4 ∧
    (∀ z : ℂ, (fromRoots (rectangleRoots x y)).eval z=0 → ‖z‖ ≤ 1) ∧
    ∃ L : FiniteBalancedHistoryLaw (rectangleRoots x y) 0 (Fin 4),
      (∀ i, L.weights i=1/4) ∧
      (∀ i, L.paths i=rectangleHistory x y (Real.sqrt (x^2-y^2)) i) ∧
      (∀ i, L.paths i 3=rectangleRoots x y i) ∧
      (∀ i, chainCost (L.paths i) ≤ 5/4) ∧
      L.endpointVariance=1 ∧
      L.meanSquareCost ≤ (25/16)*L.endpointVariance := by sorry
