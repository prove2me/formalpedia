-- Prove2me | Theorems.hex_81.hex_ce.Thm_CountKSat_Value_value_net_eq_cntN
-- name    : CountKSat.Value.value_net_eq_cntN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:20:00.040761+00:00
-- url     : https://prove2.me/theorems/81cebecd-1783-4b10-9ae3-b9630159db49
-- title:
--   Value: value net eq cnt N
-- statement:
--   The value of the network of a formula in which exactly the variables below n occur is the number
--   of its satisfying assignments on n variables.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/Value.lean#L39-L68
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/Value.lean#L39-L68

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.SatNet
open CountKSat.Value

theorem CountKSat.Value.value_net_eq_cntN {g μ k n : ℕ} {x : Fml} (hk : ∀ C ∈ x, C.length ≤ k) (hm : x.length ≤ g * μ)
    (hlt : ∀ C ∈ x, ∀ l ∈ C, l.1 < n) (hocc : ∀ i < n, ∃ C ∈ x, ∃ l ∈ C, l.1 = i) :
    (net x g μ k).value = cntN n x := by sorry
