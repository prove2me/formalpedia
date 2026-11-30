-- Prove2me | Theorems.hex_83.hex_d0.Thm_Groundwork_length_cut_of_le
-- name    : Groundwork.length_cut_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:41:18.901199+00:00
-- url     : https://prove2.me/theorems/83d074e6-365c-4df5-855a-a4b02c01199c
-- title:
--   Groundwork: length cut of le
-- statement:
--   The Groundwork construction uses the length cut of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Chunks.lean#L152-L161
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Chunks.lean#L152-L161

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_1b.hex_7a.Def_Groundwork_Net_Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
set_option autoImplicit false
section
open Groundwork
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem Groundwork.length_cut_of_le (c : ι → ℕ) (d : List Bool) (e : List ι) (w : List Bool)
    (hw : (e.map c).sum ≤ w.length) {i : ι} (h : i ∈ e) : (cut c d e w i).length = c i := by sorry
