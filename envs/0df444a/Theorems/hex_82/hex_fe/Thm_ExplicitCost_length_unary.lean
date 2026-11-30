-- Prove2me | Theorems.hex_82.hex_fe.Thm_ExplicitCost_length_unary
-- name    : ExplicitCost.length_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:10:44.296189+00:00
-- url     : https://prove2.me/theorems/82fe4c03-2d95-47d8-9538-eacb3ed31d77
-- title:
--   Explicit Cost: length unary
-- statement:
--   The length of a number in unary.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/CliqueReads.lean#L51-L51
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/CliqueReads.lean#L51-L51

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Definitions.hex_07.hex_7b.Def_ClauseBound_Alg_Level
import Mathlib.Tactic
import Definitions.hex_76.hex_1e.Def_CountedRecursion_CliqueReads
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed

theorem ExplicitCost.length_unary (n : ℕ) : (unary n).length = n := by sorry
