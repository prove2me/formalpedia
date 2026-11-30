-- Prove2me | Theorems.hex_d3.hex_17.Thm_QueryMachines_Bridge_everyWordIsCompared
-- name    : QueryMachines.Bridge.everyWordIsCompared
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:14:04.842181+00:00
-- url     : https://prove2.me/theorems/d3177822-8b48-4a6b-9bf2-c0eadfdcf6e7
-- title:
--   Bridge: every Word Is Compared
-- statement:
--   Whether the word of a value is at most as long as a padding string is decided in polynomial
--   time, for every coding.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/RunFor.lean#L80-L80
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/RunFor.lean#L80-L80

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_87.hex_9e.Def_CountedToPadded_Compare
import Definitions.hex_87.hex_77.Def_ToTuring_Closure_Fold
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_14.hex_0a.Def_CountedToPadded_RunFor
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge
open Groundwork Groundwork.PolyT PaddedDescent.F Proof

theorem QueryMachines.Bridge.everyWordIsCompared : EveryWordIsCompared := by sorry
