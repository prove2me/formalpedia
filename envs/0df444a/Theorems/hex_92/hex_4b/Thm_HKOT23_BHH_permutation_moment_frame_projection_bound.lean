-- Prove2me | Theorems.hex_92.hex_4b.Thm_HKOT23_BHH_permutation_moment_frame_projection_bound
-- name    : HKOT23.BHH.permutation_moment_frame_projection_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:02.548263+00:00
-- url     : https://prove2.me/theorems/924ba24b-43e9-5e52-ba60-3e790253b61c
-- title:
--   Permutation moment frames approximate their span projections
-- statement:
--   Let $d\ge1$, $k\in\mathbb N$, and suppose $(k+1)^2\le d$. Write $F=\operatorname{permutationMomentFrame}(d,k)$ for the frame operator of the normalized, vectorized permutation matrices at tensor order $k+1$, and $P=\operatorname{permutationMomentProjection}(d,k)$ for its support projection. Then
--   $$\|F-P\|_{\mathrm{op}}\le\frac{(k+1)^2}{d}.$$
--
--   This is the quasi-orthogonality estimate connecting permutation frames with exact moment-span projections.
-- source:
--   Local proved source: [Solutions/HKOT23BHHMomentQuasiOrthogonality.lean, lines 61–72](/home/krivi/internship/lean/Solutions/HKOT23BHHMomentQuasiOrthogonality.lean:61) (source module Solutions.HKOT23BHHMomentQuasiOrthogonality). BHH16 permutation-frame quasi-orthogonality, in the moment coordinates of tensor order k+1; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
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
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem HKOT23.BHH.permutation_moment_frame_projection_bound {d : ℕ} (hd : 0 < d)
    (k : ℕ) (hk : ((k+1:ℕ):ℝ)^2 ≤ d) :
    ‖HKOT23.BHH.permutationMomentFrame d k-HKOT23.BHH.permutationMomentProjection d k‖ ≤ ((k+1:ℕ):ℝ)^2/d := by sorry
