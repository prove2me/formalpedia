-- Prove2me | Theorems.hex_ad.hex_54.Thm_HKOT23_BHH_blockDiagonalMatrix_norm_le
-- name    : HKOT23.BHH.blockDiagonalMatrix_norm_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:57:57.115087+00:00
-- url     : https://prove2.me/theorems/ad5466f9-7824-5cd6-8757-f8c1b01e2eda
-- title:
--   Uniform norm bound for a finite block diagonal matrix
-- statement:
--   Let $I,K$ be finite sets, let $Y_i\in\mathbb C^{K\times K}$ for $i\in I$, and let $C\ge0$. If $\|Y_i\|_{\rm op}\le C$ for every $i$, then
--   $$\|\operatorname{diag}_{i\in I}(Y_i)\|_{\rm op}\le C.$$
--
--   This controls operators assembled from uniformly bounded independent coordinate blocks.
-- source:
--   Local Lean source: `Solutions/HKOT23BlockDiagonalNorm.lean`, lines 21–51 (module `Solutions.HKOT23BlockDiagonalNorm`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Mathlib
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.blockDiagonalMatrix_norm_le {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (Y : I → Matrix K K ℂ) (C : ℝ) (hC : 0 ≤ C) (hY : ∀ i,‖Y i‖ ≤ C) :
    ‖HKOT23.BHH.blockDiagonalMatrix Y‖ ≤ C := by sorry
