-- Prove2me | Theorems.hex_b6.hex_1d.Thm_CircuitLowerBound_Form_not_all_iff
-- name    : CircuitLowerBound.Form.not_all_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:58:56.305061+00:00
-- url     : https://prove2.me/theorems/b61de90b-06ea-48da-9927-01876fce151a
-- title:
--   Form: not all iff
-- statement:
--   Not all clauses of the formula of a table are satisfied: some clause is violated.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L343-L354
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L343-L354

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

theorem CircuitLowerBound.Form.not_all_iff (e : MCode) (L P : ℕ) (f : ℕ → Bool) :
    (¬∀ D ∈ tabF e L P, ∃ l ∈ D, f l.1 = l.2) ↔ ∃ j < 2 ^ nb e L, ∀ l ∈ clauseAt e L P j, f l.1 ≠ l.2 := by sorry
