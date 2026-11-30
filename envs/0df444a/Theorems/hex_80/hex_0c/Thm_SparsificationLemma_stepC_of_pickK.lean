-- Prove2me | Theorems.hex_80.hex_0c.Thm_SparsificationLemma_stepC_of_pickK
-- name    : SparsificationLemma.stepC_of_pickK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:51:41.859217+00:00
-- url     : https://prove2.me/theorems/800c2c9a-01bf-4e18-a831-77a883c2095e
-- title:
--   Sparsification Lemma: step C of pick K
-- statement:
--   The two children of a node at which the rule picks H, with P the list of the E ∖ H.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L77-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L77-L78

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

theorem SparsificationLemma.stepC_of_pickK {θ : ℕ → ℕ} {k : ℕ} {x : CNode} {H : PCl} {P : PFml} (hp : pickK θ k x.1 = some (H, P)) :
    stepC θ k x = some ((addP [H] x.1, x.2), (addP P x.1, negU H ++ x.2)) := by sorry
