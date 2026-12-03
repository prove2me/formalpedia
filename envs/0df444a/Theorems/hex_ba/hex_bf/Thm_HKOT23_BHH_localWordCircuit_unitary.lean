-- Prove2me | Theorems.hex_ba.hex_bf.Thm_HKOT23_BHH_localWordCircuit_unitary
-- name    : HKOT23.BHH.localWordCircuit_unitary
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:42.535826+00:00
-- url     : https://prove2.me/theorems/babfa726-3eef-5458-bf0f-7e4b5ccd3ebd
-- title:
--   Unitarity of a circuit assembled from adjacent local gates
-- statement:
--   Let $b\ge2$ be a register length, let $n\in\mathbb N$, choose adjacent edges $e_t\in\{0,\ldots,b-2\}$, and choose two-qubit unitaries $U_t\in\mathrm U(4)$ for $t\in\{0,\ldots,n-1\}$. The constructed local-word circuit has a unitary matrix:
--   $$U_{\mathrm{localWordCircuit}(e,U)}\in\mathrm U(2^b).$$
--
--   This validates the adjacent-word circuit architecture used to define local random walks.
-- source:
--   Local Lean source: `Solutions/HKOT23LocalCircuitArchitecture.lean`, lines 45–48 (module `Solutions.HKOT23LocalCircuitArchitecture`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_8d.hex_66.Def_HKOT23Verified_Section5CircuitValidity
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms QuantumLTF.Membership
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.localWordCircuit_unitary {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    (edges : Fin n → Fin (b-1)) (gates : Fin n → Matrix.unitaryGroup (Fin 4) ℂ) :
    (HKOT23.BHH.localWordCircuit hb n edges gates).unitary ∈ Matrix.unitaryGroup (Qubits b) ℂ := by sorry
