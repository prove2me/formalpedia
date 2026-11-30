-- Prove2me | Theorems.hex_ae.hex_05.Thm_GraphProblems_Color_sat_asg
-- name    : GraphProblems.Color.sat_asg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T18:41:53.252696+00:00
-- url     : https://prove2.me/theorems/ae0546e9-c762-4b71-82db-21fce6c21a03
-- title:
--   Color: sat asg
-- statement:
--   The assignment of a proper coloring satisfies the formula.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Color.lean#L88-L97
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Color.lean#L88-L97

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e9.hex_11.Def_GraphProblems_Blocks
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
set_option autoImplicit false
section
section
open GraphProblems
open Groundwork Groundwork.Prog CountKSat Finset
open GraphProblems.Color
open Blocks

theorem GraphProblems.Color.sat_asg (hAdj : StAdj) {n k : ℕ} (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin k)) : Sat (ext (asg col)) (colorF k n (matrix G)) := by sorry
