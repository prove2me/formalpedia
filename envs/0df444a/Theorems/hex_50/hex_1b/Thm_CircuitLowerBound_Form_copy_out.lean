-- Prove2me | Theorems.hex_50.hex_1b.Thm_CircuitLowerBound_Form_copy_out
-- name    : CircuitLowerBound.Form.copy_out
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:54:55.673054+00:00
-- url     : https://prove2.me/theorems/501b1c26-b94a-4b69-ab5e-bed6cb82fec5
-- title:
--   Form: copy out
-- statement:
--   The output wire of a copy carries the output of the circuit on the input that the wires named by
--   o carry.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L268-L277
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L268-L277

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Mathlib.Tactic
import Definitions.hex_82.hex_01.Def_CircuitLowerBound_Circ_Form
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Form

theorem CircuitLowerBound.Form.copy_out (a : ℕ → Bool) {L N : ℕ} (o : List ℕ) (off : ℕ) {C : List GateD} (hL : 1 ≤ L) (hC : WF L C) (hE : GE a N (reloc L N o off C)) :
    a (rho L N o off (L + C.length - 1)) = eval (toC C) ((List.range L).map fun k => a (o.getD (off + k) 0)) := by sorry
