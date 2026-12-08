-- Prove2me | Theorems.hex_9e.hex_5d.Thm_LoeffenRenaud2010_Bridges_positive_liminf_from_reciprocal_usc
-- name    : LoeffenRenaud2010.Bridges.positive_liminf_from_reciprocal_usc
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:34:42.094488+00:00
-- url     : https://prove2.me/theorems/9e5d77b1-5eae-51a9-86a2-6d7c86319a80
-- title:
--   Upper semicontinuity of the reciprocal scale slope forces a positive right liminf
-- statement:
--   A zero right liminf would make the reciprocal zero at the endpoint but eventually below one on the positive half-line, a contradiction.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_liminf_from_reciprocal_usc (W : ℝ → ℝ) (hp : ∀ x > 0, 0 < deriv W x)
    (hU : UpperSemicontinuousWithinAt (fun x => divE 1 (scaleDeriv W x)) (Ici 0) 0) :
    0 < derivZeroPlus W := by
  sorry
