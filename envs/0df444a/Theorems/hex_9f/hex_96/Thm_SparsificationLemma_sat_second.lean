-- Prove2me | Theorems.hex_9f.hex_96.Thm_SparsificationLemma_sat_second
-- name    : SparsificationLemma.sat_second
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:52:05.482902+00:00
-- url     : https://prove2.me/theorems/9f9696be-42ff-43e9-a0ab-8056ec9978fd
-- title:
--   Sparsification Lemma: sat second
-- statement:
--   b satisfies the second child exactly if it satisfies the node and makes no literal of H true.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L89-L94
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L89-L94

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

theorem SparsificationLemma.sat_second {θ : ℕ → ℕ} {k : ℕ} {x : CNode} {H : PCl} {P : PFml} (hp : pickK θ k x.1 = some (H, P)) (b : ℕ → Bool) :
    Sat b (leafF (addP P x.1, negU H ++ x.2)) ↔ Sat b (leafF x) ∧ ¬ ∃ ω ∈ H, b ω.1 = ω.2 := by sorry
