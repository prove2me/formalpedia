-- Prove2me | Theorems.hex_4e.hex_34.Thm_HKOT23_BHH_multiControlUnitary_circuit
-- name    : HKOT23.BHH.multiControlUnitary_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:42.48692+00:00
-- url     : https://prove2.me/theorems/4e34018a-be03-5465-9e3d-252f5c7a630f
-- title:
--   Exact circuit realization of a multiply controlled one-qubit unitary
-- statement:
--   For every natural number $n$ and every one-qubit unitary $U\in\mathrm U(2)$, there exists a circuit $c$ over the formalized gate set $\operatorname{gates12}$, on $n+1$ qubits, with
--   $$\operatorname{unitary}(c)=\operatorname{multiControlUnitary}(n,U).$$
--   The operator on the right applies $U$ to the target when all $n$ control bits are true and otherwise acts as the identity.
--
--   This is the exact circuit consequence of the checked Barenco control recursion.
-- source:
--   Local proved source: [Solutions/HKOT23BarencoRegisterRecursion.lean, lines 81–83](/home/krivi/internship/lean/Solutions/HKOT23BarencoRegisterRecursion.lean:81) (source module Solutions.HKOT23BarencoRegisterRecursion). Barenco et al., Elementary gates for quantum computation, https://arxiv.org/abs/quant-ph/9503016; local exact-generation support for BHH16 Lemma 17 and HKOT23 Appendix C.

import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.multiControlUnitary_circuit (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 (n+1),c.unitary=(HKOT23.BHH.multiControlUnitary n U).val := by sorry
