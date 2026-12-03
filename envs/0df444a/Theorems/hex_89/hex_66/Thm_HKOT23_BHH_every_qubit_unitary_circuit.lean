-- Prove2me | Theorems.hex_89.hex_66.Thm_HKOT23_BHH_every_qubit_unitary_circuit
-- name    : HKOT23.BHH.every_qubit_unitary_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:15:55.994446+00:00
-- url     : https://prove2.me/theorems/89663097-8682-5cbf-96e4-326d1b696550
-- title:
--   Every qubit-register unitary has an exact finite small-gate circuit
-- statement:
--   For every natural $n$ and every complex unitary matrix $U$ on $(n+1)$ qubits, there is a finite circuit $c$ over the actual gate set of all one- and two-qubit unitary gates such that $$\operatorname{unitary}(c)=U.$$ Its embedding semantics use the existing register wires and introduce no ancillas. The proof combines exact small-gate universality with a realization theorem for the generated subgroup, including adjoint circuits for inverses. The statement asserts existence of a finite circuit and makes no complexity claim.
-- source:
--   Barenco et al., Elementary gates for quantum computation, Lemma 7.5 and Section 8, including the cited Reck elimination: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local Lean proof for HKOT23 Appendix C.

import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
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
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
import Theorems.hex_cc.hex_c6.Thm_HKOT23_BHH_smallGateGeneratedGroup_succ
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.every_qubit_unitary_circuit {n : ℕ}
    (U : Matrix.unitaryGroup (Qubits (n+1)) ℂ) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 (n+1),c.unitary=U.val := by sorry
