-- Prove2me | Theorems.hex_6b.hex_14.Thm_NamesInOrder_onEverySolver_of
-- name    : NamesInOrder.onEverySolver_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:34:34.724699+00:00
-- url     : https://prove2.me/theorems/6b1497d7-fecd-4c7e-9c3b-915a2c201a8d
-- title:
--   Names In Order: on Every Solver of
-- statement:
--   The chain for every solver.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Chain.lean#L61-L77
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/NamesInOrder/Chain.lean#L61-L77

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_fe.hex_f8.Def_MainRoute_General
import Definitions.hex_81.hex_ce.Def_MainRoute_EveryMachine
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_f6.hex_cd.Def_MinOfBounds_Main
import Definitions.hex_8e.hex_c9.Def_MinOfBounds_Rename
import Definitions.hex_cd.hex_be.Def_MinOfBounds_Arith
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_13.hex_b3.Def_VariableBound_Paper_Forms
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_06.hex_cb.Def_NamesInOrder_Chain
set_option autoImplicit false
section
section
open NamesInOrder
open Turing Groundwork PaddedDescent.F ClauseBound.Alg Wrap TwoMachines MainTheoremForms MinOfBounds PairsToBound MainRoute
open Sat3 (CNF)

theorem NamesInOrder.onEverySolver_of (hBoth : BothBoundsOnEverySolver) (hAlone : BoundInMWithoutThePolynomial) (hAlt : EveryDirectAlternationMeetsTheBound) : OnEverySolver := by sorry
