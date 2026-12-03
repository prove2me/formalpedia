-- Prove2me | Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
-- name    : HKOT23.BHH.euclidean_frame_support_eq_spanProjection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:31.352153+00:00
-- url     : https://prove2.me/theorems/ceabf2d2-5acf-520b-b3a0-0e637e846827
-- title:
--   Support of a Euclidean frame operator is its span projection
-- statement:
--   Let $I,J$ be finite sets and let $(v_j)_{j\in J}$ be vectors in $\mathbb C^I$. Form the column matrix $B$ with columns $v_j$. If $\operatorname{supp}(BB^*)$ denotes the spectral support projection, then its associated continuous Euclidean operator is
--   $$\operatorname{supp}(BB^*)=P_{\operatorname{span}\{v_j:j\in J\}}.$$
--
--   This identifies the matrix spectral construction with the geometric orthogonal projection onto a frame span.
-- source:
--   Local Lean source: `Solutions/HKOT23FrameSpanProjection.lean`, lines 66–84 (module `Solutions.HKOT23FrameSpanProjection`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_58.hex_18.Thm_HKOT23_BHH_frameSpanProjection_isStarProjection
import Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
import Theorems.hex_97.hex_44.Thm_HKOT23_BHH_spectralSupport_mul
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.euclidean_frame_support_eq_spanProjection {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (HKOT23.BHH.spectralSupport (HKOT23.BHH.euclideanFrameColumns v*(HKOT23.BHH.euclideanFrameColumns v).conjTranspose)
        (Matrix.posSemidef_self_mul_conjTranspose (HKOT23.BHH.euclideanFrameColumns v)).isHermitian)=
      HKOT23.BHH.frameSpanProjection v := by sorry
