-- Prove2me | Theorems.hex_84.hex_12.Thm_Groundwork_Sparsify_red_subset
-- name    : Groundwork.Sparsify.red_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:31:04.1935+00:00
-- url     : https://prove2.me/theorems/8412a2fa-f416-415f-8461-d1c9d1040dfa
-- title:
--   Sparsify: red subset
-- statement:
--   The Sparsify construction uses the red subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/Sparsify.lean#L43-L43
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/Sparsify.lean#L43-L43

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.Ring.Nat
import Definitions.hex_26.hex_2f.Def_StepMachines_Math_Sparsify
set_option autoImplicit false
section
open Groundwork Groundwork.Sparsify
open Finset
variable {α : Type*} [DecidableEq α]

theorem Groundwork.Sparsify.red_subset (F : Finset (Finset α)) : red F ⊆ F := by sorry
