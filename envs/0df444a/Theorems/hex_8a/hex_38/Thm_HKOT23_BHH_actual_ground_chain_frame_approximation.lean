-- Prove2me | Theorems.hex_8a.hex_38.Thm_HKOT23_BHH_actual_ground_chain_frame_approximation
-- name    : HKOT23.BHH.actual_ground_chain_frame_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:25:38.915607+00:00
-- url     : https://prove2.me/theorems/8a382c51-37fb-5f72-aae2-0f1289f103f4
-- title:
--   Approximation of the actual chain ground projection by a permutation frame
-- statement:
--   Let $b\ge2$ be the number of qubits and let $k\in\mathbb N$ satisfy $(k+1)^2\le2^b$. Write $F_{2,k+1,b}$ for the permutation chain frame, $G_{b,k}$ for the orthogonal projection onto the local moment Hamiltonian ground space, and $R$ for reindexing along the moment-to-chain equivalence. Then, in operator norm,
--   $$\|F_{2,k+1,b}-R(G_{b,k})\|\le\frac{(k+1)^2}{2^b}.$$
--
--   This transports the proved ground-projection approximation into chain tensor coordinates for the BHH mixing argument.
-- source:
--   Local Lean source: `Solutions/HKOT23GroundChainCoordinates.lean`, lines 42–52 (module `Solutions.HKOT23GroundChainCoordinates`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
import Theorems.hex_00.hex_db.Thm_HKOT23_BHH_localGroundProjection_frame_approximation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.actual_ground_chain_frame_approximation {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^b) :
    ‖HKOT23.BHH.permutationChainFrame 2 (k+1) b-
      section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k b) (HKOT23.BHH.localGroundProjection hb k)‖ ≤
        ((k+1:ℕ):ℝ)^2/(2:ℝ)^b := by sorry
