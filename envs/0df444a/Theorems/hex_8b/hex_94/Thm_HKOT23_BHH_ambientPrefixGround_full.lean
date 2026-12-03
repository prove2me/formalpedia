-- Prove2me | Theorems.hex_8b.hex_94.Thm_HKOT23_BHH_ambientPrefixGround_full
-- name    : HKOT23.BHH.ambientPrefixGround_full
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:01.896717+00:00
-- url     : https://prove2.me/theorems/8b940f80-9014-5d9a-bc98-c9a78b817f82
-- title:
--   The full ambient prefix ground projection is the source Hamiltonian ground projection
-- statement:
--   Let $b\ge2$ and $k\in\mathbb N$. Put $P_e=\operatorname{placedHaarMoment}(b,e,k)$ for the $b-1$ adjacent edges, and let $G_n=\operatorname{ambientPrefixGround}(P,n)$ be the common fixed-space projection for the first $n$ edges. If $G_{\mathrm{loc}}=\operatorname{localGroundProjection}(b,k)$ is the spectral ground projector of the full local moment Hamiltonian, and $\mathcal C$ is matrix-to-Euclidean-operator conversion, then
--   $$G_{b-1}=\mathcal C(G_{\mathrm{loc}}).$$
--
--   This identifies terminal ground-space orthogonality in the ambient martingale construction with the actual source Hamiltonian condition.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientMomentHamiltonian.lean, theorem at line 85](/home/krivi/internship/lean/Solutions/HKOT23AmbientMomentHamiltonian.lean:85) (source module Solutions.HKOT23AmbientMomentHamiltonian). Local identification of actual restricted BHH moment Hamiltonians with common fixed-space projections in one original ambient chain space. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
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
import Theorems.hex_29.hex_7b.Thm_HKOT23_BHH_restricted_spectral_ground_eq
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.ambientPrefixGround_full {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    HKOT23.BHH.ambientPrefixGround (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) (b-1)=
      (Matrix.toEuclideanCLM (𝕜 := ℂ)) (HKOT23.BHH.localGroundProjection hb k) := by sorry
