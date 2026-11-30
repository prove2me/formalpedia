-- Prove2me | Theorems.hex_60.hex_a4.Thm_ExplicitCost_pTr_mk
-- name    : ExplicitCost.pTr_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:40:13.671646+00:00
-- url     : https://prove2.me/theorems/60a478f4-4743-4cb0-8780-cee9113d9c4c
-- title:
--   Explicit Cost: p Tr mk
-- statement:
--   Its direction.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/ParentNumbers.lean#L40-L40
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/ParentNumbers.lean#L40-L40

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_97.hex_3e.Def_CountedRecursion_PatternIs
import Definitions.hex_cc.hex_62.Def_Printed_GroupingProcs
import Mathlib.Tactic
import Definitions.hex_eb.hex_67.Def_CountedRecursion_ParentNumbers
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {D : PiecesCounted.Data} {c x₀ K g lam B y x : ℕ} {tr : Bool} {W : ℕ → List Bool → ℤ}

theorem ExplicitCost.pTr_mk : pTr (mkParent D K g lam B tr y x) = tr := by sorry
