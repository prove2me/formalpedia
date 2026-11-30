-- Prove2me | Theorems.hex_81.hex_68.Thm_ExplicitCost_sumAndDivide_poly
-- name    : ExplicitCost.sumAndDivide_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:19:10.651291+00:00
-- url     : https://prove2.me/theorems/816812bc-a13a-452e-b0d5-4c66dad3baaf
-- title:
--   Explicit Cost: sum And Divide poly
-- statement:
--   The sum over the patterns and the division.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolySolver.lean#L35-L36
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolySolver.lean#L35-L36

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ed.hex_5d.Def_CountedRecursion_PolySolverData
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules
import Definitions.hex_84.hex_80.Def_CountedRecursion_Numbers
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Mathlib.Tactic
import Definitions.hex_0a.hex_cc.Def_CountedRecursion_PolySolver
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.CertGridG Eight Eight.SecNetworks QueryMachines Printed

theorem ExplicitCost.sumAndDivide_poly (hG : groupingCall.PolyTimeSteps) (c : ℕ) : (sumAndDivide c).PolyTimeSteps := by sorry
