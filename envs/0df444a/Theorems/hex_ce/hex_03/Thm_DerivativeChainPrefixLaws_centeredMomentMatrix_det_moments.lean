-- Prove2me | Theorems.hex_ce.hex_03.Thm_DerivativeChainPrefixLaws_centeredMomentMatrix_det_moments
-- name    : DerivativeChainPrefixLaws.centeredMomentMatrix_det_moments
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:20.456084+00:00
-- url     : https://prove2.me/theorems/ce034776-bdac-4411-b0f7-ffbbf96fb994
-- title:
--   A planar moment determinant in terms of complex moments
-- statement:
--   For arbitrary real weights $w_i$, complex points $z_i$, and a center $u$, let $C=\sum_i w_i v_i v_i^{\mathsf T}$, where $v_i=(\Re(z_i-u),\Im(z_i-u))$. For any finite index set,
--   $$\det C=\frac{\left(\sum_i w_i|z_i-u|^2\right)^2-\left|\sum_i w_i(z_i-u)^2\right|^2}{4}.$$
--   No nonnegativity, normalization, or mean constraint is assumed.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/CovarianceIdentities.lean, lines 50-56, SHA-256 1cbb6fea3de713872a043d8f8d01b55b6217642dda41811d9fe53d29c58e1a09. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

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

theorem DerivativeChainPrefixLaws.centeredMomentMatrix_det_moments {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    (centeredMomentMatrix w z u).det=
      ((∑ i,w i*‖z i-u‖^2)^2-‖∑ i,(w i:ℂ)*(z i-u)^2‖^2)/4 := by sorry
