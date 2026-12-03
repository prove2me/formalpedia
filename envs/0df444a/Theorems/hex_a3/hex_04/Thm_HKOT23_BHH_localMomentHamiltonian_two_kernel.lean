-- Prove2me | Theorems.hex_a3.hex_04.Thm_HKOT23_BHH_localMomentHamiltonian_two_kernel
-- name    : HKOT23.BHH.localMomentHamiltonian_two_kernel
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:28.775363+00:00
-- url     : https://prove2.me/theorems/a30413d1-847c-5d11-b5a0-b28a1ef0bab4
-- title:
--   Kernel of the two-qubit local moment Hamiltonian
-- statement:
--   For every $k\in\mathbb N$, the two-qubit local moment Hamiltonian $H_{2,k}$ has kernel
--   $$\ker H_{2,k}=\mathcal P_{4,k},$$
--   where $\mathcal P_{4,k}$ is the span of vectorized permutation operators on $(\mathbb C^4)^{\otimes(k+1)}$. This is the two-site ground-space identification for the adjacent-gate construction.
-- source:
--   Local Lean source: `Solutions/HKOT23AdjacentGenerationReduction.lean`, lines 76–80 (module `Solutions.HKOT23AdjacentGenerationReduction`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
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
import Theorems.hex_7a.hex_c0.Thm_HKOT23_BHH_adjacentGeneratedGroup_two
import Theorems.hex_4e.hex_80.Thm_HKOT23_BHH_localMomentHamiltonian_kernel_eq_permutationSpan_of_generation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localMomentHamiltonian_two_kernel (k : ℕ) :
    LinearMap.ker (HKOT23.BHH.localMomentHamiltonian (b := 2) (by decide) k).mulVecLin=
      HKOT23.BHH.permutationMomentSpan 4 k := by sorry
