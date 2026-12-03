-- Prove2me | Theorems.hex_ac.hex_ac.Thm_HKOT23_BHH_localEmbeddedUnitary_two
-- name    : HKOT23.BHH.localEmbeddedUnitary_two
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:42.165339+00:00
-- url     : https://prove2.me/theorems/acace8b2-5a7d-58cc-a418-95337d41942e
-- title:
--   Embedding a gate in a two-qubit register is the identity embedding
-- statement:
--   For every $U\in\mathrm U(4)$, the adjacent two-qubit embedding into a register consisting of exactly two qubits, at its unique edge $0$, satisfies
--   $$\operatorname{localEmbeddedUnitary}(b=2,\mathrm{edge}=0,U)=U.$$
--
--   This identifies the two-qubit base case of the local moment Hamiltonian with the unrestricted four-dimensional Haar moment operator.
-- source:
--   Local proved source: [Solutions/HKOT23AdjacentGenerationReduction.lean, lines 53–67](/home/krivi/internship/lean/Solutions/HKOT23AdjacentGenerationReduction.lean:53) (source module Solutions.HKOT23AdjacentGenerationReduction). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localEmbeddedUnitary_two (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    HKOT23.BHH.localEmbeddedUnitary (b := 2) (by decide) 0 U=U := by sorry
