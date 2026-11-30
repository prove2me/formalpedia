-- Prove2me | Theorems.hex_8a.hex_2d.Thm_Printed_bitsOut_unary
-- name    : Printed.bitsOut_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:41:36.50346+00:00
-- url     : https://prove2.me/theorems/8a2dc786-50e8-4843-919e-4207aff27ffc
-- title:
--   Printed: bits Out unary
-- statement:
--   B' in unary is computed in polynomial time from the input.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/GroupingPoly.lean#L85-L95
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/GroupingPoly.lean#L85-L95

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_ac.Def_Printed_Programs
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_73.hex_d9.Def_Eight_ViaGrouping_Keeps
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Mathlib.Tactic
import Definitions.hex_c3.hex_13.Def_Printed_GroupingPoly
set_option autoImplicit false
section
section
open Printed
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping QueryMachines QueryMachines.QueryMachine

theorem Printed.bitsOut_unary (K g : ℕ) : Unary fun cx : NetInput × ℕ => bitsOut K g (asked.P cx.1) (asked.B cx.1) := by sorry
