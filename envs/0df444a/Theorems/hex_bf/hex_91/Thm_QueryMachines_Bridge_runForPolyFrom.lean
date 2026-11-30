-- Prove2me | Theorems.hex_bf.hex_91.Thm_QueryMachines_Bridge_runForPolyFrom
-- name    : QueryMachines.Bridge.runForPolyFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:15:27.419588+00:00
-- url     : https://prove2.me/theorems/bf912fc0-c2a8-47fb-9889-259bef42f73b
-- title:
--   Bridge: run For Poly From
-- statement:
--   `RunForPoly` follows from `EveryWordIsCompared`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/RunFor.lean#L90-L116
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/RunFor.lean#L90-L116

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

theorem QueryMachines.Bridge.runForPolyFrom : RunForPolyFrom := by sorry
