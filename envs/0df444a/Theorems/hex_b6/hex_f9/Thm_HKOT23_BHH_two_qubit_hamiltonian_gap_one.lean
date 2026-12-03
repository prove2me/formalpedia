-- Prove2me | Theorems.hex_b6.hex_f9.Thm_HKOT23_BHH_two_qubit_hamiltonian_gap_one
-- name    : HKOT23.BHH.two_qubit_hamiltonian_gap_one
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:00.725163+00:00
-- url     : https://prove2.me/theorems/b6f90983-05d0-5fba-a5d5-2ec15bae3ec3
-- title:
--   A two-qubit local Hamiltonian lower-gap estimate
-- statement:
--   For every $k\in\mathbb N$, let $H_{2,k}$ be the local moment Hamiltonian on two qubits, and let $P_{4,k}=\operatorname{canonicalHaarMomentMatrix}(4,k)$ be the global Haar moment projection of tensor order $k+1$. Then
--   $$H_{2,k}-(I-P_{4,k})\succeq0.$$
--   Equivalently, $H_{2,k}\succeq I-P_{4,k}$ in the positive-semidefinite matrix order.
--
--   This supplies the unit lower-gap comparison in the two-qubit base case.
-- source:
--   Local proved source: [Solutions/HKOT23AdjacentGenerationReduction.lean, lines 99–102](/home/krivi/internship/lean/Solutions/HKOT23AdjacentGenerationReduction.lean:99) (source module Solutions.HKOT23AdjacentGenerationReduction). BHH16 local moment-Hamiltonian two-qubit base case; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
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
import Theorems.hex_ac.hex_ac.Thm_HKOT23_BHH_localEmbeddedUnitary_two
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.two_qubit_hamiltonian_gap_one (k : ℕ) :
    (HKOT23.BHH.localMomentHamiltonian (b := 2) (by decide) k-(1-HKOT23.BHH.canonicalHaarMomentMatrix 4 k)).PosSemidef := by sorry
