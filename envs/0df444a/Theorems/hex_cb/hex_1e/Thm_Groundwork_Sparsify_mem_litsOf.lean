-- Prove2me | Theorems.hex_cb.hex_1e.Thm_Groundwork_Sparsify_mem_litsOf
-- name    : Groundwork.Sparsify.mem_litsOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:23:19.114581+00:00
-- url     : https://prove2.me/theorems/cb1e8231-bfa0-4f98-aae5-ce69719aabdb
-- title:
--   Sparsify: mem lits Of
-- statement:
--   The Sparsify construction uses the mem lits Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SparsifyProg.lean#L107-L109
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SparsifyProg.lean#L107-L109

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_63.hex_8c.Def_StepMachines_Math_SparsifyList
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
set_option autoImplicit false
section
open Groundwork Groundwork.Sparsify
open Finset

theorem Groundwork.Sparsify.mem_litsOf {s : PFml} {C : PCl} (hC : C ∈ s) {a : PLit} (ha : a ∈ C) : a ∈ litsOf s := by sorry
