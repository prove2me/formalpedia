-- Prove2me | Theorems.hex_b6.hex_7f.Thm_HKOT23_BHH_weightedFrame_norm_le
-- name    : HKOT23.BHH.weightedFrame_norm_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:02.9827+00:00
-- url     : https://prove2.me/theorems/b67f2527-a5b8-5eb6-b358-65031a4de6c5
-- title:
--   The norm of a weighted frame is controlled by its synthesis map
-- statement:
--   Let $I,J,K$ be finite sets, let $B\in M_{I\times J}(\mathbb C)$ have columns $b_j$, and let $Y_j\in M_K(\mathbb C)$ satisfy $\|Y_j\|_{\mathrm{op}}\le C$ for a real number $C\ge0$. Denote by $\mathcal B:\mathbb C^J\to\mathbb C^I$ the Euclidean linear map with matrix $B$. Then
--   $$\left\|\sum_{j\in J}|b_j\rangle\langle b_j|\otimes Y_j\right\|_{\mathrm{op}}\le\|\mathcal B\|^2C.$$
--   The sum is $\operatorname{weightedFrameMatrix}(B,Y)$.
--
--   This is the amplified-frame compression bound behind the overlap norm estimates.
-- source:
--   Local proved source: [Solutions/HKOT23WeightedFrameNorm.lean, lines 47–71](/home/krivi/internship/lean/Solutions/HKOT23WeightedFrameNorm.lean:47) (source module Solutions.HKOT23WeightedFrameNorm). BHH16 Eq. (79), implemented by amplified-frame compression and a block-diagonal norm bound; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Mathlib
import Theorems.hex_95.hex_34.Thm_HKOT23_BHH_amplifyMatrix_norm_le
import Theorems.hex_ad.hex_54.Thm_HKOT23_BHH_blockDiagonalMatrix_norm_le
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.weightedFrame_norm_le {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix B Y‖ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖^2*C := by sorry
