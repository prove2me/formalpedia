-- Prove2me | Theorems.hex_5a.hex_3e.Thm_ExplicitCost_abs_value_le
-- name    : ExplicitCost.abs_value_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:36:07.600026+00:00
-- url     : https://prove2.me/theorems/5a3ecc66-8b2b-4abb-97e3-efe2bc84ba4d
-- title:
--   Explicit Cost: abs value le
-- statement:
--   The value of a network: at most (2^P)^g terms, each a product of g values of the W_a and at most
--   g² values of the Ψ_{a,b}.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingCall.lean#L41-L71
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingCall.lean#L41-L71

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_85.hex_dd.Def_ExplicitCost_GroupingSearch
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_51.hex_ef.Def_Printed_GroupingRun
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Mathlib.Tactic
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Theorems.hex_57.hex_2f.Thm_ClauseBound_Alg_Level_abs_value_le
import Theorems.hex_53.hex_d8.Thm_Groundwork_Prog_abs_value_le

set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed

theorem ExplicitCost.abs_value_le {g : ℕ} {N : Net g} {P B : ℕ} (h : N.Is P B) : |N.value| ≤ 2 ^ (g * P + g * B + g ^ 2 * B) := by sorry
