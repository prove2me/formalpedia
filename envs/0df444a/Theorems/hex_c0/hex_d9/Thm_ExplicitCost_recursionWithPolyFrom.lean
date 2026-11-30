-- Prove2me | Theorems.hex_c0.hex_d9.Thm_ExplicitCost_recursionWithPolyFrom
-- name    : ExplicitCost.recursionWithPolyFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:23:01.689747+00:00
-- url     : https://prove2.me/theorems/c0d9e3d9-4264-406e-a5c2-cf7f91137cf4
-- title:
--   Explicit Cost: recursion With Poly From
-- statement:
--   `RecursionWithPolyFrom`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyEnd.lean#L43-L43
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyEnd.lean#L43-L43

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

theorem ExplicitCost.recursionWithPolyFrom : RecursionWithPolyFrom := by sorry
