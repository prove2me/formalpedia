-- Prove2me | Theorems.hex_53.hex_15.Thm_GraphProblems_DomTree_sat_heavy
-- name    : GraphProblems.DomTree.sat_heavy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:02:11.660458+00:00
-- url     : https://prove2.me/theorems/531565e0-ed6a-4d01-b5f8-883ae0eca238
-- title:
--   Dom Tree: sat heavy
-- statement:
--   The heavy child: the node, and no variable of H is true.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/DomTree.lean#L71-L86
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/DomTree.lean#L71-L86

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.map


set_option autoImplicit false
section
open GraphProblems GraphProblems.DomTree
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat Finset
variable {n : ℕ} {a : Fin n → Bool}

theorem GraphProblems.DomTree.sat_heavy {O : List (List ℕ)} {F : Fml} {H : List ℕ} :
    Sat a ((O.map fun D => D.filter fun u => !H.contains u).map posC ++ ((H.map fun u => [(u, false)]) ++ F)) ↔
      Sat a (O.map posC ++ F) ∧ ¬Hit a H := by sorry
