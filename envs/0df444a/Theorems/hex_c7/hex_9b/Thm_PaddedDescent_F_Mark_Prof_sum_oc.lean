-- Prove2me | Theorems.hex_c7.hex_9b.Thm_PaddedDescent_F_Mark_Prof_sum_oc
-- name    : PaddedDescent.F.Mark.Prof.sum_oc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:08:06.338203+00:00
-- url     : https://prove2.me/theorems/c79b26a1-3bfe-40ed-99e0-e105e300ec17
-- title:
--   Prof: sum oc
-- statement:
--   The owned members of a layer, summed over the nodes, are the members of the layer.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkProf.lean#L237-L250
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkProf.lean#L237-L250

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_e6.hex_04.Def_StepMachines_Math_Digits
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Prof
open Groundwork Groundwork.Prog Groundwork.Grid Finset

theorem PaddedDescent.F.Mark.Prof.sum_oc {k g n : ℕ} {Ls : List Fml} (hg : 0 < g) (h : WfL k n Ls) {P : Finset ℕ} (hP : P ⊆ range (cls Ls).length) (i : ℕ) :
    ∑ a ∈ range g, oc g n Ls P a i = (layP Ls P i).card := by sorry
