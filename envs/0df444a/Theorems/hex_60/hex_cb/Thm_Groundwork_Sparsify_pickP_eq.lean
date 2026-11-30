-- Prove2me | Theorems.hex_60.hex_cb.Thm_Groundwork_Sparsify_pickP_eq
-- name    : Groundwork.Sparsify.pickP_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:14:27.244744+00:00
-- url     : https://prove2.me/theorems/60cb680a-cbf9-4be3-9c09-9d93914c473e
-- title:
--   Sparsify: pick P eq
-- statement:
--   `pickP` with its case distinctions written by `Option.elim`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L70-L89
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Sparsify.lean#L70-L89

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_46.hex_88.Def_StepMachines_Math_SparsifyProg
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_16.hex_f7.Def_ToTuring_Poly_Sparsify
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea


set_option autoImplicit false
section
section
open Groundwork Groundwork.Sparsify
variable {α : Type} [Enc α]

theorem Groundwork.Sparsify.pickP_eq (τ : ℕ) (s : PFml) : pickP τ s =
    ((litsOf s).find? fun a => decide (τ ≤ (overP s 2 [a]).length)).elim
      (((List.product (litsOf s) (litsOf s)).find? fun ab =>
          !(ab.1 == ab.2) && decide (τ ≤ (overP s 3 [ab.1, ab.2]).length)).elim
        (((litsOf s).find? fun a => decide (2 * τ ^ 3 ≤ (overP s 3 [a]).length)).elim none
          fun a => some ([a], greedyP (τ ^ 2) [] ((overP s 3 [a]).map (minusP [a]))))
        fun ab => some ([ab.1, ab.2], ((overP s 3 [ab.1, ab.2]).take τ).map (minusP [ab.1, ab.2])))
      fun a => some ([a], ((overP s 2 [a]).take τ).map (minusP [a])) := by sorry
