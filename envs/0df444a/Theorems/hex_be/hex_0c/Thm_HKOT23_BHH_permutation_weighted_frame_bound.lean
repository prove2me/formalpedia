-- Prove2me | Theorems.hex_be.hex_0c.Thm_HKOT23_BHH_permutation_weighted_frame_bound
-- name    : HKOT23.BHH.permutation_weighted_frame_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:07.628055+00:00
-- url     : https://prove2.me/theorems/be0cf839-7b45-51a2-acd0-8b2e9045fb22
-- title:
--   A weighted permutation-chain frame bound
-- statement:
--   Let $d\ge1$, $r,n\in\mathbb N$ with $r^2\le d^n$, and $K$ a finite set. For $\pi\in S_r$, let $b_\pi=\operatorname{permutationVector}(d,r,\pi)^{\otimes n}$, and let $Y_\pi\in M_K(\mathbb C)$ satisfy $\|Y_\pi\|_{\mathrm{op}}\le C$ for a real number $C\ge0$. Then
--   $$\left\|\sum_{\pi\in S_r}|b_\pi\rangle\langle b_\pi|\otimes Y_\pi\right\|_{\mathrm{op}}\le\left(1+\frac{r^2}{d^n}\right)C.$$
--   The sum is the formally defined weighted frame matrix.
--
--   This controls the matrix-valued weights in the overlap-residual expansion.
-- source:
--   Local proved source: [Solutions/HKOT23BHHWeightedFrame.lean, lines 11–28](/home/krivi/internship/lean/Solutions/HKOT23BHHWeightedFrame.lean:11) (source module Solutions.HKOT23BHHWeightedFrame). BHH16 weighted-frame operator estimate (79) and chain Gram control; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_b6.hex_7f.Thm_HKOT23_BHH_weightedFrame_norm_le
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.permutation_weighted_frame_bound {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n)
    {K : Type*} [Fintype K] [DecidableEq K]
    (Y : Equiv.Perm (Fin r) → Matrix K K ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hY : ∀ π,‖Y π‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix (HKOT23.BHH.permutationChainFrameMatrix d r n) Y‖ ≤
      (1+(r:ℝ)^2/(d:ℝ)^n)*C := by sorry
