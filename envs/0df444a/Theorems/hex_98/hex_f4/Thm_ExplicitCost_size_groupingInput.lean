-- Prove2me | Theorems.hex_98.hex_f4.Thm_ExplicitCost_size_groupingInput
-- name    : ExplicitCost.size_groupingInput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:16:21.02839+00:00
-- url     : https://prove2.me/theorems/98f4a3dc-fd6d-4072-8d5a-ae91c9f8104c
-- title:
--   Explicit Cost: size grouping Input
-- statement:
--   The size of the input of the procedure.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingSearch.lean#L89-L93
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingSearch.lean#L89-L93

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Definitions.hex_7a.hex_2b.Def_Exits_Tested
import Definitions.hex_83.hex_8b.Def_Eight_ViaGrouping_Search
import Mathlib.Tactic
import Definitions.hex_85.hex_dd.Def_ExplicitCost_GroupingSearch
import Theorems.hex_73.hex_2d.Thm_PaddedDescent_F_Mark_InvS_size

set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed

theorem ExplicitCost.size_groupingInput (a b K : ℕ) {g : ℕ} (N : Net g) (P B : ℕ) :
    size (groupingInput a b K N P B) = size (a, b) + (2 * K + 2 * g + 2 + size (netInput N P B)) := by sorry
