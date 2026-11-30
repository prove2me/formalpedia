-- Prove2me | Theorems.hex_7d.hex_71.Thm_SparsificationLemma_sat_addP
-- name    : SparsificationLemma.sat_addP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:06:33.032953+00:00
-- url     : https://prove2.me/theorems/7d71072b-c83b-460d-995e-6f508aa17431
-- title:
--   Sparsification Lemma: sat add P
-- statement:
--   b satisfies `addP A s` exactly if it satisfies A and s: a clause that `addP` deletes contains a
--   clause of A.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L53-L53
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L53-L53

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Tauto
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate
open CountKSat.StepCount

theorem SparsificationLemma.sat_addP (b : ℕ → Bool) (A s : PFml) : Sat b (addP A s) ↔ Sat b A ∧ Sat b s := by sorry
