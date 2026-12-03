-- Prove2me | Theorems.hex_60.hex_8e.Thm_HKOT23_BHH_permutationMomentProjection_eq_Haar
-- name    : HKOT23.BHH.permutationMomentProjection_eq_Haar
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:17:57.062361+00:00
-- url     : https://prove2.me/theorems/608e761d-2787-50dd-9c41-7b23c90d4b6c
-- title:
--   Permutation moment projection equals the canonical Haar average
-- statement:
--   For every positive dimension $d$ and every $k\in\mathbb N$,
--   $$P_{\mathcal P_{d,k}}=H_{d,k},$$
--   where $P_{\mathcal P_{d,k}}$ is the orthogonal projection onto the span of vectorized permutation operators on $(\mathbb C^d)^{\otimes(k+1)}$ and $H_{d,k}$ is the canonical Haar moment matrix. This identifies the explicit permutation-span projection with the actual Haar average.
-- source:
--   Local Lean source: `Solutions/HKOT23ActualGroundProjection.lean`, lines 64–73 (module `Solutions.HKOT23ActualGroundProjection`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3b.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_range_permutationSpan
import Theorems.hex_4d.hex_b4.Thm_HKOT23_BHH_hermitian_projection_eq_of_range_eq
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.permutationMomentProjection_eq_Haar {d : ℕ} (hd : 0 < d) (k : ℕ) :
    HKOT23.BHH.permutationMomentProjection d k=HKOT23.BHH.canonicalHaarMomentMatrix d k := by sorry
