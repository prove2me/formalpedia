-- Prove2me | Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
-- name    : HKOT23.BHH.frame_operator_support_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:30.385483+00:00
-- url     : https://prove2.me/theorems/827e87b7-45a5-5ddb-88a8-f8fa2f1d3956
-- title:
--   A near-identity Gram matrix controls the frame support error
-- statement:
--   Let $I,J$ be finite sets, let $B\in\mathbb C^{I\times J}$, and let $\varepsilon\ge0$. If its Gram matrix satisfies $\|B^*B-I\|_{\rm op}\le\varepsilon$, then
--   $$\|BB^*-\operatorname{supp}(BB^*)\|_{\rm op}\le\varepsilon.$$
--
--   The support is the spectral projection onto the nonzero spectrum of the positive semidefinite matrix $BB^*$. This turns a Gram bound into a bound for the corresponding frame operator against its range projection.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHFrameSupport.lean`, lines 41–77 (module `Solutions.HKOT23BHHFrameSupport`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
import Theorems.hex_a7.hex_52.Thm_HKOT23_BHH_nonzero_frame_eigenvalue_bound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.frame_operator_support_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) (eps : ℝ) (heps : 0 ≤ eps)
    (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) :
    let hA := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
    ‖B*B.conjTranspose-HKOT23.BHH.spectralSupport (B*B.conjTranspose) hA‖ ≤ eps := by sorry
