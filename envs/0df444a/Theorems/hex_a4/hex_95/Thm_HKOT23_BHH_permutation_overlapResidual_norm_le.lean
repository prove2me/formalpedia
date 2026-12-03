-- Prove2me | Theorems.hex_a4.hex_95.Thm_HKOT23_BHH_permutation_overlapResidual_norm_le
-- name    : HKOT23.BHH.permutation_overlapResidual_norm_le
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:03.791826+00:00
-- url     : https://prove2.me/theorems/a495777d-201d-517e-99c8-ce4edfa39e27
-- title:
--   A direct norm bound for the permutation overlap residual
-- statement:
--   Let $d\ge1$ and $r,\ell\in\mathbb N$ satisfy $r^2\le d^\ell$. For any $i\in S_r$, let $v_\pi=\operatorname{permutationVector}(d,r,\pi)$. Then the overlap-residual operator defined from this family satisfies
--   $$\|\operatorname{overlapResidual}(v,\ell,i)\|_{\mathrm{op}}\le\frac{r^2}{d^\ell}.$$
--
--   This is the direct overlap estimate with exponent $\ell$ used with the enlarged logarithmic mixing window.
-- source:
--   Local proved source: [Solutions/HKOT23BHHOverlapResidual.lean, lines 102–120](/home/krivi/internship/lean/Solutions/HKOT23BHHOverlapResidual.lean:102) (source module Solutions.HKOT23BHHOverlapResidual). BHH16 Eq. (74), using the valid direct ell-power residual bound rather than the stronger printed squared-overlap step; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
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
import Theorems.hex_8a.hex_fe.Thm_HKOT23_BHH_overlapResidual_norm_le
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_27.hex_90.Thm_HKOT23_BHH_rising_factorial_ratio_bound
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem HKOT23.BHH.permutation_overlapResidual_norm_le {d : ℕ} (hd : 0 < d)
    (r ell : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^ell) (i : Equiv.Perm (Fin r)) :
    ‖HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector d r) ell i‖ ≤ (r:ℝ)^2/(d:ℝ)^ell := by sorry
