-- Prove2me | Theorems.hex_b9.hex_a1.Thm_DerivativeChainPhaseLock_rectangle_kappa_le
-- name    : DerivativeChainPhaseLock.rectangle_kappa_le
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:30.243198+00:00
-- url     : https://prove2.me/theorems/b9a132ba-7367-4479-8fc6-72bd1f5f8735
-- title:
--   The normalized rectangle has kappa at most twenty-five sixteenths
-- statement:
--   For $0\le y\le x$ and $x^2+y^2=1$, let $a$ be the four source slots $x\pm iy,-x\pm iy$. For endpoint weights $w_i\ge0$ with total mass one and centroid mean, let $V(w)$ be their variance about the centroid, and let $C(w)$ be the weighted sum of squared minimal complete-history costs to the corresponding endpoints. Define $\kappa(a)=\inf_{V(w)>0} C(w)/V(w)$. Then
--
--   $$\kappa(a)\le25/16.$$
--
--   This is a normalized rectangular source class bound, including coincident slots allowed by the hypotheses.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/RectangleKappa.lean, lines 7-10, SHA-256 e753dde6bf4f64b51d2e962db050a26e8569694655d4c789a7657e51802c3a87. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_d2.hex_23.Def_DerivativeChainAnalytic_RectangleGeometry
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
open DerivativeChainPrivate DerivativeChainFiniteHistory DerivativeChainPrefixLaws
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.rectangle_kappa_le (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxy : x^2+y^2=1) : kappa (rectangleRoots x y) ≤ 25/16 := by sorry
