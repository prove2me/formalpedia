-- Prove2me | Theorems.hex_c0.hex_12.Thm_HKOT23_BHH_localMomentHamiltonian_vectorization_kernel_iff
-- name    : HKOT23.BHH.localMomentHamiltonian_vectorization_kernel_iff
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:22.106179+00:00
-- url     : https://prove2.me/theorems/c012479d-231d-567f-ba24-402b4e628d57
-- title:
--   Vectorization identifies the local moment kernel with a local commutant
-- statement:
--   Let $b\ge2$, $k\in\mathbb N$, and let $M$ be a complex matrix indexed by words of length $k+1$ over $\{0,\ldots,2^b-1\}$. Let $\operatorname{vec}_{b,k}$ denote the formalized moment vectorization and $H_{b,k}$ the local moment Hamiltonian. Then
--   $$H_{b,k}\operatorname{vec}_{b,k}(M)=0\quad\Longleftrightarrow\quad U_e^{\otimes(k+1)}M=MU_e^{\otimes(k+1)}\ \text{for every adjacent edge }e\text{ and }U\in\mathrm U(4),$$
--   where $U_e$ is the unitary $U$ embedded on edge $e$.
--
--   This connects the Hamiltonian kernel to the commutant argument in the Schur–Weyl analysis.
-- source:
--   Local proved source: [Solutions/HKOT23BHHGroundSpaceCommutant.lean, lines 30–41](/home/krivi/internship/lean/Solutions/HKOT23BHHGroundSpaceCommutant.lean:30) (source module Solutions.HKOT23BHHGroundSpaceCommutant). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_a9.hex_20.Thm_HKOT23_BHH_placedHaarMoment_fixed_iff
import Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
import Theorems.hex_d0.hex_f2.Thm_HKOT23_BHH_unitaryMomentMap_vectorization
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem HKOT23.BHH.localMomentHamiltonian_vectorization_kernel_iff {b : ℕ} (hb : 2 ≤ b)
    (k : ℕ) (M : Matrix (Fin (k+1) → Fin (2^b)) (Fin (k+1) → Fin (2^b)) ℂ) :
    (HKOT23.BHH.localMomentHamiltonian hb k).mulVec (HKOT23.BHH.momentVectorization (2^b) k M).ofLp=0 ↔
      ∀ (edge : Fin (b-1)) (U : Matrix.unitaryGroup (Fin 4) ℂ),
        tensorPower (HKOT23.BHH.localEmbeddedUnitary hb edge U).val (k+1)*M=
          M*tensorPower (HKOT23.BHH.localEmbeddedUnitary hb edge U).val (k+1) := by sorry
