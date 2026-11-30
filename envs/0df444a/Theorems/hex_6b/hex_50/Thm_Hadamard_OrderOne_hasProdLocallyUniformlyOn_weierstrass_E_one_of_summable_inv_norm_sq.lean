-- Prove2me | Theorems.hex_6b.hex_50.Thm_Hadamard_OrderOne_hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq
-- name    : Hadamard.OrderOne.hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:42.595517+00:00
-- url     : https://prove2.me/theorems/6b50169b-dff4-40d0-a956-09ea9e65238c
-- title:
--   Order One: has Prod Locally Uniformly On weierstrass E one of summable inv norm sq
-- statement:
--   The Order One construction uses the has Prod Locally Uniformly On weierstrass E one of summable inv norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L21-L109
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/LocallyUniformProduct.lean#L21-L109

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne

theorem Hadamard.OrderOne.hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2)) :
    HasProdLocallyUniformlyOn (fun i (w : ℂ) => weierstrass_E 1 (w / z i))
      (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) (Set.univ : Set ℂ) := by sorry
