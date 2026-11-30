-- Prove2me | Theorems.hex_76.hex_a7.Thm_CountedRoute_onEveryMachineWithQueryAccessFrom
-- name    : CountedRoute.onEveryMachineWithQueryAccessFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T10:01:36.628799+00:00
-- url     : https://prove2.me/theorems/76a73800-f966-4410-81a4-408c03b9d306
-- title:
--   Counted Route: on Every Machine With Query Access From
-- statement:
--   The chain from counted operations, from the step to the padding string and the chains for every
--   solver.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/CountedRoute/Main.lean#L40-L60
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/CountedRoute/Main.lean#L40-L60

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e2.hex_dd.Def_CountedRoute_Defs
import Definitions.hex_e1.hex_57.Def_ThmVariables_PartA
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
import Definitions.hex_14.hex_dd.Def_CountedInstance_Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_06.hex_d4.Def_CountedRoute_Main
set_option autoImplicit false
section
section
open CountedRoute
open Turing Groundwork PaddedDescent.F ClauseBound.Alg QueryMachines QueryMachines.Bridge Printed CliqueLevels MainTheoremForms PairsToBound MainRoute NamesInOrder
open Sat3 (CNF)

theorem CountedRoute.onEveryMachineWithQueryAccessFrom : OnEveryMachineWithQueryAccessFrom := by sorry
