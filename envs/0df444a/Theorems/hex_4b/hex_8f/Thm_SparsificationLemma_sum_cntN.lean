-- Prove2me | Theorems.hex_4b.hex_8f.Thm_SparsificationLemma_sum_cntN
-- name    : SparsificationLemma.sum_cntN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:51:50.83279+00:00
-- url     : https://prove2.me/theorems/4b8f456f-68d4-4f98-907e-bc7368a1adbb
-- title:
--   Sparsification Lemma: sum cnt N
-- statement:
--   The sum of the counts of the formulas of Φ is the sum, over the assignments, of the number of
--   positions of Φ that the assignment satisfies.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L170-L173
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/One.lean#L170-L173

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
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate
open CountKSat.StepCount

theorem SparsificationLemma.sum_cntN (n : ℕ) (Φ : List PFml) : (Φ.map (cntN n)).sum = ∑ a : Fin n → Bool, Φ.countP fun Ψ => decide (Sat (ext a) Ψ) := by sorry
