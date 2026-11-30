-- Prove2me | Theorems.hex_58.hex_fc.Thm_Hadamard_OrderOne_tendsto_norm_atTop_of_summable_inv_norm_sq
-- name    : Hadamard.OrderOne.tendsto_norm_atTop_of_summable_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:52:18.534233+00:00
-- url     : https://prove2.me/theorems/58fc2f9b-800f-44c4-962f-ed343217b83e
-- title:
--   Order One: tendsto norm at Top of summable inv norm sq
-- statement:
--   The Order One construction uses the tendsto norm at Top of summable inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/CofiniteControl.lean#L86-L107
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/CofiniteControl.lean#L86-L107

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
set_option autoImplicit false
open Filter
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.tendsto_norm_atTop_of_summable_inv_norm_sq {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2)) :
    Tendsto (fun i : ι => ‖z i‖) cofinite atTop := by sorry
