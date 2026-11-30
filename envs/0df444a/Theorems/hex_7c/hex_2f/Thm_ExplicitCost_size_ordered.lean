-- Prove2me | Theorems.hex_7c.hex_2f.Thm_ExplicitCost_size_ordered
-- name    : ExplicitCost.size_ordered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:06:52.632556+00:00
-- url     : https://prove2.me/theorems/7c2f7b02-6c6a-4f1e-8b65-31d31a4a3358
-- title:
--   Explicit Cost: size ordered
-- statement:
--   A query for Ψ put in order has the same size.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/RowPairRun.lean#L44-L49
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/RowPairRun.lean#L44-L49

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_01.Def_CountedRecursion_RowWeightRun
import Mathlib.Tactic
import Definitions.hex_30.hex_37.Def_CountedRecursion_RowPairRun
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {D : PiecesCounted.Data} {c x₀ g lam y B tq Lam : ℕ} {tr : Bool} {W : ℕ → List Bool → ℤ}

theorem ExplicitCost.size_ordered (q : PsiQ) : size (ordered q) = size q := by sorry
