-- Prove2me | Theorems.hex_aa.hex_e1.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_pair_sum
-- name    : DerivativeChainPrefixLaws.centeredMomentMatrix_det_pair_sum
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:20.560386+00:00
-- url     : https://prove2.me/theorems/aae16725-f881-418e-8234-90dbdba38f80
-- title:
--   A planar moment determinant as a pair-area sum
-- statement:
--   For arbitrary real weights $w_i$, complex points $z_i$, and center $u$, put $v_i=(\Re(z_i-u),\Im(z_i-u))$ and $C=\sum_i w_i v_i v_i^{\mathsf T}$. Then
--   $$\det C=\frac12\sum_{i,j}w_iw_j\det(v_i,v_j)^2.$$
--   The index set is finite; the weights need not be nonnegative or normalized.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceIdentities.lean, lines 89-95, SHA-256 1cbb6fea3de713872a043d8f8d01b55b6217642dda41811d9fe53d29c58e1a09. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.centeredMomentMatrix_det_pair_sum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    (centeredMomentMatrix w z u).det=
      (∑ i,∑ j,w i*w j*((z i-u).re*(z j-u).im-(z i-u).im*(z j-u).re)^2)/2 := by sorry
