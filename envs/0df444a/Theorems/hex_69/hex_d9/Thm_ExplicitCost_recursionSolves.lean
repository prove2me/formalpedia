-- Prove2me | Theorems.hex_69.hex_d9.Thm_ExplicitCost_recursionSolves
-- name    : ExplicitCost.recursionSolves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:33:36.580956+00:00
-- url     : https://prove2.me/theorems/69d989be-c701-4d3b-889b-d29a4d305f9d
-- title:
--   Explicit Cost: recursion Solves
-- statement:
--   **Theorem A (b)**, in the one form that is also the hypothesis of Theorem D (a).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/Main.lean#L96-L96
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/Main.lean#L96-L96

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_6d.Def_CountedRecursion_Base
import Definitions.hex_2b.hex_10.Def_CountedRecursion_BothNetworks
import Definitions.hex_63.hex_67.Def_CountedRecursion_ChildIsGood
import Definitions.hex_38.hex_5c.Def_CountedRecursion_ProcedureCost
import Definitions.hex_9d.hex_d0.Def_CountedRecursion_SolverStep
import Definitions.hex_3f.hex_f5.Def_CountedRecursion_Meets
import Definitions.hex_01.hex_2f.Def_CountedRecursion_Expansion
import Definitions.hex_5d.hex_62.Def_CountedRecursion_Totals
import Definitions.hex_33.hex_74.Def_CountedRecursion_CaseTwo
import Definitions.hex_9a.hex_60.Def_CountedRecursion_LabelCrude
import Definitions.hex_86.hex_3b.Def_CountedRecursion_TotalCount
import Definitions.hex_3a.hex_33.Def_CountedRecursion_TotalRoom
import Definitions.hex_9f.hex_ac.Def_CountedRecursion_RoomWithin
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Definitions.hex_3e.hex_15.Def_CountedRecursion_PolyAll
import Definitions.hex_5f.hex_2f.Def_CountedRecursion_EndCounted
import Definitions.hex_08.hex_2f.Def_CountedRecursion_EndPlugged
import Definitions.hex_d1.hex_34.Def_CountedRecursion_EndSolves
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_29.hex_05.Def_Tower_TowerRuns
import Definitions.hex_b7.hex_0a.Def_PiecesCounted_Oracle
import Definitions.hex_ee.hex_c0.Def_PiecesCounted_Assume
import Definitions.hex_26.hex_d4.Def_CountedRecursion_Main
set_option autoImplicit false
section
section
open ExplicitCost
open QueryMachines

theorem ExplicitCost.recursionSolves : RecursionSolves := by sorry
