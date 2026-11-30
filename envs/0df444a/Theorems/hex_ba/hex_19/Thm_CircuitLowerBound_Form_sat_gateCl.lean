-- Prove2me | Theorems.hex_ba.hex_19.Thm_CircuitLowerBound_Form_sat_gateCl
-- name    : CircuitLowerBound.Form.sat_gateCl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:53:51.165258+00:00
-- url     : https://prove2.me/theorems/ba19d3b6-0989-4282-8c40-86be61c584dc
-- title:
--   Form: sat gate Cl
-- statement:
--   The Form construction uses the sat gate Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L168-L172
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L168-L172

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
set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Form

theorem CircuitLowerBound.Form.sat_gateCl (a : ℕ → Bool) (i : ℕ) (g : GateD) :
    (∀ D ∈ gateCl i g, ∃ l ∈ D, a l.1 = l.2) ↔ a i = g.toGate.op (a g.2.1) (a g.2.2) := by sorry
