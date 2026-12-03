-- Prove2me | Theorems.hex_d1.hex_55.Thm_HKOT23_BHH_tensor_weighted_frame_norm_of_gram_error
-- name    : HKOT23.BHH.tensor_weighted_frame_norm_of_gram_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:01.097179+00:00
-- url     : https://prove2.me/theorems/d1553e00-a378-5ed5-bc41-434fabf2d259
-- title:
--   A tensor weighted-frame bound from Gram error
-- statement:
--   Let $E,F$ be complex Hilbert spaces with finite orthonormal bases $b=(b_i)_{i\in I}$ and $c=(c_q)_{q\in K}$, and assume their normed tensor product is complete. Let $J$ be a finite nonempty set, $v_j\in E$, and $Y_j:F\to F$ bounded linear operators. Let $B_{ij}=\langle b_i,v_j\rangle$. If real numbers $\varepsilon,C$ satisfy $C\ge0$, $\|B^*B-I\|\le\varepsilon$, and $\|Y_j\|\le C$ for all $j$, then
--   $$\left\|\sum_{j\in J}|v_j\rangle\langle v_j|\otimes Y_j\right\|\le(1+\varepsilon)C.$$
--
--   This transports the matrix weighted-frame estimate to tensor-product operators in arbitrary finite orthonormal coordinates.
-- source:
--   Local proved source: [Solutions/HKOT23TensorWeightedFrame.lean, lines 10–38](/home/krivi/internship/lean/Solutions/HKOT23TensorWeightedFrame.lean:10) (source module Solutions.HKOT23TensorWeightedFrame). Local tensor-coordinate form of the BHH16 weighted-frame estimate (79); BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_e5.hex_93.Def_HKOT23Verified_HKOT23TensorOperatorCoordinates
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Mathlib
import Theorems.hex_ff.hex_b2.Thm_HKOT23_BHH_orthonormalOperatorMatrix_norm
import Theorems.hex_b6.hex_7f.Thm_HKOT23_BHH_weightedFrame_norm_le
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.tensor_weighted_frame_norm_of_gram_error {E F I K J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [CompleteSpace (E ⊗[ℂ] F)]
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (b : OrthonormalBasis I ℂ E) (c : OrthonormalBasis K ℂ F)
    (v : J → E) (Y : J → F →L[ℂ] F) (eps C : ℝ)
    (hGram : ‖(Matrix.of (fun i j => (b.repr (v j)).ofLp i)).conjTranspose*
      (Matrix.of (fun i j => (b.repr (v j)).ofLp i))-1‖ ≤ eps)
    (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖∑ j,TensorProduct.mapL (InnerProductSpace.rankOne ℂ (v j) (v j)) (Y j)‖ ≤
      (1+eps)*C := by sorry
