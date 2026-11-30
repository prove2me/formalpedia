-- Prove2me | Theorems.hex_97.hex_87.Thm_Coding_padRow_eq
-- name    : Coding.padRow_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:28:51.715952+00:00
-- url     : https://prove2.me/theorems/97872ea3-f2fc-4cf9-834f-595786fb8494
-- title:
--   Coding: pad Row eq
-- statement:
--   `padRow` written with `pieceRow`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Coding/Grid.lean#L70-L70
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Coding/Grid.lean#L70-L70

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_71.Def_Coding_GridDefs
import Definitions.hex_42.hex_fa.Def_Coding_OccLists
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Mathlib.Tactic.Ring
import Definitions.hex_f1.hex_45.Def_Coding_Grid
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.flatMap


set_option autoImplicit false
section
section
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Grid ClauseBound.Alg ClauseBound.Alg.GridNet Eight.SecNetworks Eight.ViaGrouping Eight.Level
variable {g : ℕ} {tr : Bool} {lam : ℕ}

theorem Coding.padRow_eq (g : ℕ) (tr : Bool) (lam a : ℕ) (z : List Bool) : padRow g tr lam a z = (List.range g).flatMap fun x => (List.range (g * g)).flatMap fun u => pieceRow g tr lam a z x u := by sorry
