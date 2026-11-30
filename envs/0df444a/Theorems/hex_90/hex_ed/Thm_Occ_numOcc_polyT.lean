-- Prove2me | Theorems.hex_90.hex_ed.Thm_Occ_numOcc_polyT
-- name    : Occ.numOcc_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:08:32.805264+00:00
-- url     : https://prove2.me/theorems/90ed07da-1b23-4faa-b149-a8fce9e230af
-- title:
--   Occ: num Occ poly T
-- statement:
--   The number of variables of Φ that occur, as a number, is computed from ((n in unary, Φ), Z) in
--   polynomial time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Occ/Main.lean#L132-L133
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Occ/Main.lean#L132-L133

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6d.Def_Occ_Defs
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Definitions.hex_2a.hex_c1.Def_Occ_Main
set_option autoImplicit false
section
section
open Occ
open Groundwork Groundwork.Prog CountKSat

theorem Occ.numOcc_polyT : PolyT fun q : (List Unit × Fml) × ℤ => numOcc q.1.2 := by sorry
