-- Prove2me | Theorems.hex_c2.hex_80.Thm_ExplicitCost_prodRange_poly
-- name    : ExplicitCost.prodRange_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:42:50.004805+00:00
-- url     : https://prove2.me/theorems/c280efe5-65a0-4e4b-8f11-ab65dda3257b
-- title:
--   Explicit Cost: prod Range poly
-- statement:
--   The product over a range.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyRules.lean#L88-L90
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyRules.lean#L88-L90

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_49.hex_75.Def_CountedRecursion_Answers
import Mathlib.Tactic
import Definitions.hex_b2.hex_72.Def_CountedRecursion_PolyRules
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork QueryMachines QueryMachines.QueryMachine Printed
variable {Q Q' A A' C α α₁ α₂ β γ : Type} [Enc Q] [Enc Q'] [Enc A] [Enc A'] [Enc α] [Enc α₁] [Enc α₂] [Enc β] [Enc γ]

theorem ExplicitCost.prodRange_poly [HasSize α] [Carried α] {N : α → ℕ} {M : QueryMachine Q A (α × ℕ) ℤ} (hN : PolyT N) (hM : M.PolyTimeSteps) : (QueryMachine.prodRange N M).PolyTimeSteps := by sorry
