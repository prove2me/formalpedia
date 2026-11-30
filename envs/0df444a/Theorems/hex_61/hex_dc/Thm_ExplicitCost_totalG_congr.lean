-- Prove2me | Theorems.hex_61.hex_dc.Thm_ExplicitCost_totalG_congr
-- name    : ExplicitCost.totalG_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:14:42.49782+00:00
-- url     : https://prove2.me/theorems/61dc0036-2e0a-4518-8a6d-77a7935dc83f
-- title:
--   Explicit Cost: total G congr
-- statement:
--   So does the total U.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/GridLemmas.lean#L64-L67
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/GridLemmas.lean#L64-L67

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_58.hex_d7.Def_CountedRecursion_SquareGrid
import Mathlib.Tactic
import Definitions.hex_6b.hex_71.Def_CountedRecursion_GridLemmas
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {P P' : PiecesF} {h ℓ : ℕ}

theorem ExplicitCost.totalG_congr (hc : P.cnt h ℓ = P'.cnt h ℓ) (hpos : 1 ≤ P.cnt h ℓ) (hcap : ∀ tr, ∀ j < P.cnt h ℓ, P.cap tr h ℓ j = P'.cap tr h ℓ j) (p d : ℕ) (tr : Bool) (y : ℕ) :
    totalG P p d tr h ℓ y = totalG P' p d tr h ℓ y := by sorry
