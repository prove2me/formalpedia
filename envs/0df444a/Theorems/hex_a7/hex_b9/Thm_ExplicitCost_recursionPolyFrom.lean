-- Prove2me | Theorems.hex_a7.hex_b9.Thm_ExplicitCost_recursionPolyFrom
-- name    : ExplicitCost.recursionPolyFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:23:02.705962+00:00
-- url     : https://prove2.me/theorems/a7b9b7be-2ec3-49ec-8f75-19464dff5782
-- title:
--   Explicit Cost: recursion Poly From
-- statement:
--   `RecursionPolyFrom`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyEnd.lean#L30-L30
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyEnd.lean#L30-L30

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_ca.hex_c1.Def_CountedRecursion_PolyProcedure
import Definitions.hex_0a.hex_cc.Def_CountedRecursion_PolySolver
import Mathlib.Tactic
import Definitions.hex_d2.hex_a6.Def_CountedRecursion_PolyEnd
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork QueryMachines Printed

theorem ExplicitCost.recursionPolyFrom : RecursionPolyFrom := by sorry
