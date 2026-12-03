-- Prove2me | Theorems.hex_60.hex_2c.Thm_HKOT23_BHH_actual_chain_ground_with_spanProjection
-- name    : HKOT23.BHH.actual_chain_ground_with_spanProjection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:24:12.902564+00:00
-- url     : https://prove2.me/theorems/602cbb94-ec5c-5aae-8475-ac08266634ee
-- title:
--   The actual chain ground projector has the permutation span in any specified basis coordinates
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, and let $e:\operatorname{Fin}(2^b)\simeq(\operatorname{Fin}(b)\to\operatorname{Fin}(2))$ be a specified basis bijection. Let $\Phi_e=\operatorname{momentChainEquivWith}(2,k,b,e)$ and let $G_{b,k}$ be the actual local moment Hamiltonian's spectral ground projector. Set $v_\pi=\operatorname{permutationVector}(2,k+1,\pi)$ for $\pi\in S_{k+1}$. Reindexing $G_{b,k}$ by $\Phi_e$ and viewing it as a continuous Euclidean operator gives
--   $$\mathcal C\bigl(\operatorname{reindex}_{\Phi_e}(G_{b,k})\bigr)=\operatorname{Proj}_{\operatorname{span}_{\mathbb C}\{v_\pi^{\otimes b}:\pi\in S_{k+1}\}}.$$
--
--   This permits the ground-space identity to be used with the actual physical bit ordering, as well as any other explicitly specified basis bijection.
-- source:
--   Local proved source: [Solutions/HKOT23PhysicalMomentCoordinates.lean, theorem at line 44](/home/krivi/internship/lean/Solutions/HKOT23PhysicalMomentCoordinates.lean:44) (source module Solutions.HKOT23PhysicalMomentCoordinates). Local coordinate transport using specified basis bijections, including the circuit register physical bit ordering, for the BHH16 ground-space and moment-operator program. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_de.hex_23.Def_HKOT23Verified_HKOT23FrameSpanProjection
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ce.hex_ab.Thm_HKOT23_BHH_euclidean_frame_support_eq_spanProjection
import Theorems.hex_a8.hex_38.Thm_HKOT23_BHH_frameSpanProjection_conj
import Theorems.hex_ee.hex_1b.Thm_HKOT23_BHH_localGroundProjection_eq_Haar
import Theorems.hex_60.hex_8e.Thm_HKOT23_BHH_permutationMomentProjection_eq_Haar
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.actual_chain_ground_with_spanProjection {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (e : Fin (2^b) ≃ (Fin b → Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (section5_reindex_hom (HKOT23.BHH.momentChainEquivWith 2 k b e) (HKOT23.BHH.localGroundProjection hb k))=
      HKOT23.BHH.frameSpanProjection (fun π => HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector 2 (k+1) π) b) := by sorry
