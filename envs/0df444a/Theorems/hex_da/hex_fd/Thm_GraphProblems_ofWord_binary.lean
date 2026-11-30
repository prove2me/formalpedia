-- Prove2me | Theorems.hex_da.hex_fd.Thm_GraphProblems_ofWord_binary
-- name    : GraphProblems.ofWord_binary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:04:08.847994+00:00
-- url     : https://prove2.me/theorems/dafd3935-6f4a-4174-8947-1797e485985d
-- title:
--   Graph Problems: of Word binary
-- statement:
--   The Graph Problems construction uses the of Word binary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Sized.lean#L77-L79
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Sized.lean#L77-L79

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Mathlib.Tactic
import Definitions.hex_af.hex_13.Def_GraphProblems_Sized
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open GraphProblems
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat Finset

theorem GraphProblems.ofWord_binary {N v : ℕ} (h : v ≤ 2 ^ N) : ofWord (SatK.binary N v) = v := by sorry
