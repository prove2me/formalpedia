-- Prove2me | Theorems.hex_72.hex_1c.Thm_WidthK_Step_lay_nextN_self
-- name    : WidthK.Step.lay_nextN_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:05:28.327391+00:00
-- url     : https://prove2.me/theorems/721c17bc-e3c4-4143-9f3c-2c2dcca14b41
-- title:
--   Step: lay next N self
-- statement:
--   At size r, N gains A and loses nothing.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Step.lean#L99-L110
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsifyWidthK/Step.lean#L99-L110

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9f.hex_43.Def_SparsifyWidthK_Interfaces
import Definitions.hex_26.hex_2f.Def_StepMachines_Math_Sparsify
import Definitions.hex_26.hex_2f.Def_StepMachines_Math_Sparsify
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
open WidthK
open Finset Groundwork Groundwork.Sparsify
variable {α : Type*} [DecidableEq α]
open WidthK.Step
variable {d : ℕ → ℕ} {F A N : Finset (Finset α)} {r : ℕ} {a : ℕ → ℕ}

theorem WidthK.Step.lay_nextN_self (hF : Reduced F) (hN : N ⊆ F) (hA : AddK d F A r) : lay (nextN N A) r = A ∪ lay N r := by sorry
