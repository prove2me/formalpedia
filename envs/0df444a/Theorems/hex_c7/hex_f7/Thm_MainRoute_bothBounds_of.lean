-- Prove2me | Theorems.hex_c7.hex_f7.Thm_MainRoute_bothBounds_of
-- name    : MainRoute.bothBounds_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:22:59.87231+00:00
-- url     : https://prove2.me/theorems/c7f72901-5d4a-4a3d-94d0-9a8e3a37a320
-- title:
--   Main Route: both Bounds of
-- statement:
--   Both bounds from one algorithm for cliques, from the chain for every solver and item (5) for
--   every solver.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/MainRoute/GeneralInM.lean#L149-L154
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/MainRoute/GeneralInM.lean#L149-L154

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_32.hex_73.Def_MainRoute_GeneralDefs
import Definitions.hex_81.hex_ce.Def_MainRoute_EveryMachine
import Definitions.hex_50.hex_87.Def_GeneralPieces_Top_EndM
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_7c.hex_3a.Def_MainRoute_GeneralInM
set_option autoImplicit false
section
section
open MainRoute
open Turing Groundwork PaddedDescent PaddedDescent.F ClauseBound.Alg Wrap TwoMachines MainTheoremForms MinOfBounds PairsToBound
open Sat3 (CNF)

theorem MainRoute.bothBounds_of (hOn : RouteOnEverySolver) (hInM : BoundInMOnEverySolver) : BothBoundsOnEverySolver := by sorry
