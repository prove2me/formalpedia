-- Prove2me | Theorems.hex_9d.hex_9a.Thm_ExplicitCost_groupingWithCall
-- name    : ExplicitCost.groupingWithCall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:35:53.201218+00:00
-- url     : https://prove2.me/theorems/9d9a00ba-18cb-4f23-bdb2-c28d4046dd8e
-- title:
--   Explicit Cost: grouping With Call
-- statement:
--   **Lemma 8 up to the call.**
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingCall.lean#L150-L151
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingCall.lean#L150-L151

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
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
open Sizes

theorem ExplicitCost.groupingWithCall : GroupingWithCall := by sorry
