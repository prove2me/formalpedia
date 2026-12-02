-- Prove2me | Theorems.hex_a7.hex_52.Thm_HKOT23_BHH_nonzero_frame_eigenvalue_bound
-- name    : HKOT23.BHH.nonzero_frame_eigenvalue_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:38.015891+00:00
-- url     : https://prove2.me/theorems/a75243dd-fba1-5c26-b616-e0fea577484b
-- title:
--   Nonzero frame eigenvalues are controlled by Gram error
-- statement:
--   Let $I,J$ be finite sets, $B\in M_{I\times J}(\mathbb C)$, and $v\in\mathbb C^I$ have Euclidean norm one. Let $\lambda,\varepsilon\in\mathbb R$ satisfy $\lambda\ne0$, $BB^*v=\lambda v$, and $\|B^*B-I\|_{\mathrm{op}}\le\varepsilon$. Then
--   $$|\lambda-1|\le\varepsilon.$$
--
--   This transfers a Gram-matrix approximation to the nonzero spectrum of the frame operator, enabling comparison with its support projection.
-- source:
--   Local proved source: [Solutions/HKOT23BHHFrameSpectrum.lean, lines 9–51](/home/krivi/internship/lean/Solutions/HKOT23BHHFrameSpectrum.lean:9) (source module Solutions.HKOT23BHHFrameSpectrum). Local frame/Gram spectral comparison underlying the support-projection estimate after BHH16 Eq. (62); BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.nonzero_frame_eigenvalue_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (B : Matrix I J ℂ)
    (v : EuclideanSpace ℂ I) (hv : ‖v‖=1) (lam eps : ℝ) (hlam : lam ≠ 0)
    (heigen : (B*B.conjTranspose).mulVec v.ofLp=(lam:ℂ) • v.ofLp)
    (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) : |lam-1| ≤ eps := by sorry
