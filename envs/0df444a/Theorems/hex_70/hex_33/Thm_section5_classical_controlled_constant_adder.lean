-- Prove2me | Theorems.hex_70.hex_33.Thm_section5_classical_controlled_constant_adder
-- name    : section5_classical_controlled_constant_adder
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:53:14.206949+00:00
-- url     : https://prove2.me/theorems/7033e689-9c39-464a-8d89-063140b1f4d2
-- title:
--   Clean controlled constant addition with at most $16w$ gates
-- statement:
--   Let $w,a\in\mathbb N$. There is a NOT/CNOT/Toffoli circuit $C$ on $(1+w)+(w+1)$ wires with $|C|\le16w$. For a control bit $b$ and a least-significant-bit-first $w$-bit unsigned value $B$, its action on the clean workspace is
--
--   $$U_C|b,B,0^{w+1}\rangle=|b,(B+ba)\bmod2^w,0^{w+1}\rangle.$$
--
--   This supplies controlled addition of a classical constant while preserving the control and restoring the workspace.
-- source:
--   Original gatesRev realization in Solutions/Section5ReversibleAdder.lean, lines 75–84, supporting Section 5 of Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3. Reused accepted arithmetic foundation: Robin Kothari, submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), credited in Solutions/Section5LcgArithmeticFoundation.lean.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_2b.hex_b1.Def_Section5Verified_Section5ClassicalArithmeticRealization
import Definitions.hex_a3.hex_ce.Def_Section5Verified_Section5ClassicalGateFoundation
import Definitions.hex_8f.hex_45.Def_Section5Verified_Section5LcgArithmeticFoundation
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Mathlib
import Theorems.hex_c7.hex_f3.Thm_Aux_w54_arith_ctrlAddConstInPlaceCircuit_implements
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

theorem section5_classical_controlled_constant_adder (w a : ℕ) :
    ∃ c : Circuit gatesRev ((1+w)+(w+1)), c.size ≤ 16*w ∧
      ∀ x : Qubits (1+w),
        act c.unitary (ket (padZero (1+w) (w+1) x))=
          ket (padZero (1+w) (w+1) (Aux_w54_arith.ctrlAddConstInPlaceFn w a x)) := by sorry
