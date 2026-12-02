-- Prove2me | Theorems.hex_95.hex_34.Thm_HKOT23_BHH_amplifyMatrix_norm_le
-- name    : HKOT23.BHH.amplifyMatrix_norm_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:00.153149+00:00
-- url     : https://prove2.me/theorems/95347c12-5e97-58fd-bfbb-1e42377c1bff
-- title:
--   Tensor amplification does not increase the operator norm
-- statement:
--   Let $I,J,K$ be finite index sets and let $B\in\mathbb C^{I\times J}$. The amplification of $B$ has entries $\widetilde B_{(i,a),(j,b)}=B_{ij}\delta_{ab}$ for $a,b\in K$. Regarding both matrices as maps between their complex Euclidean spaces,
--   $$\|\widetilde B\|_{\rm op}\le\|B\|_{\rm op}.$$
--
--   The inequality also covers an empty ancillary index set. It permits norm bounds to pass to operators acting trivially on an additional tensor factor.
-- source:
--   Local Lean source: `Solutions/HKOT23MatrixAmplification.lean`, lines 47–78 (module `Solutions.HKOT23MatrixAmplification`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Mathlib
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.amplifyMatrix_norm_le {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (B : Matrix I J ℂ) :
    ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.amplifyMatrix (K := K) B)‖ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖ := by sorry
