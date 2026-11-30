-- Prove2me | Theorems.hex_52.hex_15.Thm_ExplicitCost_const_poly
-- name    : ExplicitCost.const_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:44:26.571889+00:00
-- url     : https://prove2.me/theorems/52156a0b-1f6e-4441-b1ed-622b05bf98e1
-- title:
--   Explicit Cost: const poly
-- statement:
--   A constant.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyRules.lean#L74-L74
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyRules.lean#L74-L74

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Mathlib.Tactic
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
attribute [local fun_prop] Groundwork.PolyT.const


set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork QueryMachines QueryMachines.QueryMachine Printed
variable {Q Q' A A' C α α₁ α₂ β γ : Type} [Enc Q] [Enc Q'] [Enc A] [Enc A'] [Enc α] [Enc α₁] [Enc α₂] [Enc β] [Enc γ]

theorem ExplicitCost.const_poly [HasSize α] [HasSize β] [Carried α] [Carried β] (b : β) : (QueryMachine.const b : QueryMachine Q A α β).PolyTimeSteps := by sorry
