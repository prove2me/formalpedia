-- Prove2me | Theorems.hex_bd.hex_c5.Thm_PaddedDescent_F_Mark_Val_markVal
-- name    : PaddedDescent.F.Mark.Val.markVal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:31:28.395724+00:00
-- url     : https://prove2.me/theorems/bdc58cfc-38d5-4f9f-aa18-3ca8472ab003
-- title:
--   Val: mark Val
-- statement:
--   The value of the network of the profile y: the signed number of pairs (σ, P), P a set of clauses
--   that σ violates, with that profile.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkVal.lean#L640-L659
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkVal.lean#L640-L659

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Val
open Groundwork Groundwork.Prog Finset PaddedDescent.F PaddedDescent.F.Mark
variable {k g n β b : ℕ} {Ls : List Fml} {y : ℕ}

theorem PaddedDescent.F.Mark.Val.markVal (hLen : StEncLen) (hCat : StEncInj) (hg : 0 < g) (h0 : 0 < b) (hb : b ≤ 2 ^ β) (hw : WfL k n Ls)
    :
    (markN g (ctx g n β b Ls y)).value =
      ∑ σ : Fin n → Bool, ∑ P ∈ (vset (ext σ) Ls).powerset, by classical exact if Match g n Ls y P then sgnP Ls P else 0 := by sorry
