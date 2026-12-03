-- Prove2me | Theorems.hex_76.hex_72.Thm_HKOT23_BHH_permutationMomentProjection_range_le_groundSpace
-- name    : HKOT23.BHH.permutationMomentProjection_range_le_groundSpace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:23.192742+00:00
-- url     : https://prove2.me/theorems/76725821-1776-5143-a3a2-e51f4db1098b
-- title:
--   The permutation moment projection has range in the local ground space
-- statement:
--   Let $b\ge2$ and $k\in\mathbb N$. Let $P=\operatorname{permutationMomentProjection}(2^b,k)$ be the orthogonal projection onto the vectorized permutation span of tensor order $k+1$, and let $H=\operatorname{localMomentHamiltonian}(b,k)$. Then
--   $$\operatorname{ran}P\subseteq\ker H.$$
--
--   This establishes that the permutation vectors are local ground vectors before the converse inclusion is obtained from generation and Schur–Weyl duality.
-- source:
--   Local proved source: [Solutions/HKOT23BHHMomentQuasiOrthogonality.lean, lines 74–93](/home/krivi/internship/lean/Solutions/HKOT23BHHMomentQuasiOrthogonality.lean:74) (source module Solutions.HKOT23BHHMomentQuasiOrthogonality). BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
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
import Theorems.hex_c0.hex_12.Thm_HKOT23_BHH_localMomentHamiltonian_vectorization_kernel_iff
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem HKOT23.BHH.permutationMomentProjection_range_le_groundSpace {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    LinearMap.range (HKOT23.BHH.permutationMomentProjection (2^b) k).mulVecLin ≤
      LinearMap.ker (HKOT23.BHH.localMomentHamiltonian hb k).mulVecLin := by sorry
