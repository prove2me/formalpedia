-- Prove2me | Theorems.hex_76.hex_51.Thm_CircuitLowerBound_Round_clause_inj
-- name    : CircuitLowerBound.Round.clause_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:58:10.961634+00:00
-- url     : https://prove2.me/theorems/7651ba32-a368-46b9-a9b7-894f572b1033
-- title:
--   Round: clause inj
-- statement:
--   The Round construction uses the clause inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/ENP/Round.lean#L161-L175
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/ENP/Round.lean#L161-L175

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_28.hex_a2.Def_PaddedDescent_Pad
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Tactic
import Definitions.hex_9a.hex_eb.Def_CircuitLowerBound_ENP_Round
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
attribute [local fun_prop] Groundwork.PolyT.flatMap


set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Round

theorem CircuitLowerBound.Round.clause_inj {C C' : List (ℕ × Bool)} {r r' : List Bool} (h : C.flatMap encLit ++ false :: r = C'.flatMap encLit ++ false :: r') : C = C' ∧ r = r' := by sorry
