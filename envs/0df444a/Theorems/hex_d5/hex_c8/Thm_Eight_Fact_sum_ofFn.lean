-- Prove2me | Theorems.hex_d5.hex_c8.Thm_Eight_Fact_sum_ofFn
-- name    : Eight.Fact.sum_ofFn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:09:42.203671+00:00
-- url     : https://prove2.me/theorems/d5c800a0-8307-43d8-a320-bd0a2b863af6
-- title:
--   Fact: sum of Fn
-- statement:
--   A sum over θ ∈ {0,1}^c, written as functions, is the sum over the words of c bits.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L50-L54
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L50-L54

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cb.Def_Eight_SecCrossing_FactDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Mathlib.Tactic
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
set_option autoImplicit false
section
section
open Eight
open Groundwork Groundwork.Prog PaddedDescent.F Finset
open Eight.Fact

theorem Eight.Fact.sum_ofFn (c : ℕ) (G : List Bool → ℤ) : ∑ θ : Pieces.Bits c, G (List.ofFn θ) = ∑ w ∈ words c, G w := by sorry
