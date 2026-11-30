-- Prove2me | Theorems.hex_76.hex_81.Thm_Hadamard_OrderOne_summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq
-- name    : Hadamard.OrderOne.summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:48:10.489894+00:00
-- url     : https://prove2.me/theorems/768161fa-0dde-49b8-a261-de68681ca6b5
-- title:
--   Order One: summable norm weierstrass E one sub one of summable inv norm sq
-- statement:
--   The Order One construction uses the summable norm weierstrass E one sub one of summable inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L23-L95
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/MultipliableFactors.lean#L23-L95

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2))
    (s : ℂ) :
    Summable (fun i : ι => ‖weierstrass_E 1 (s / z i) - 1‖) := by sorry
