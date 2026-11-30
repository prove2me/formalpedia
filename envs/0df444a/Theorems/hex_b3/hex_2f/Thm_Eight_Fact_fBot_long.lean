-- Prove2me | Theorems.hex_b3.hex_2f.Thm_Eight_Fact_fBot_long
-- name    : Eight.Fact.fBot_long
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:53:31.6492+00:00
-- url     : https://prove2.me/theorems/b32f337f-8c92-4d91-bfbc-b91498e4782f
-- title:
--   Fact: f Bot long
-- statement:
--   The second function at θ = (Q, θ'): f'(·,θ) = f'_Q(·,θ') if |Q| = i, and 0 otherwise.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L202-L204
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/SecCrossing_Fact.lean#L202-L204

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cb.Def_Eight_SecCrossing_FactDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Mathlib.Tactic
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open Eight
open Groundwork Groundwork.Prog PaddedDescent.F Finset
open Eight.Fact

theorem Eight.Fact.fBot_long {tr : Bool} {i : ℕ} {a b Q w : List Bool} (hL : useLong tr a.length i = true) (hQ : Q.length = tOf a.length) :
    fBot (tr, i, a, b, Q ++ w) = if Q.count true = i then prodL (tOf a.length) (botAt tr Q w a b) else 0 := by sorry
