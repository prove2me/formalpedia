-- Prove2me | Theorems.hex_a3.hex_bf.Thm_classify_connected_nnreal_interval
-- name    : classify_connected_nnreal_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:16.851939+00:00
-- url     : https://prove2.me/theorems/a3bf201a-a552-4321-b219-f6f2f3a18d6e
-- title:
--   classify connected nnreal interval: classify connected nnreal interval
-- statement:
--   The classify connected nnreal interval construction uses the classify connected nnreal interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L947-L1375
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L947-L1375

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem classify_connected_nnreal_interval (U : Set NNReal) (hu : IsOpen U) (hc : IsConnected U) :
  (∃ x y, (Set.Ioo x y = U)) ∨
  (∃ (x : NNReal), (Set.Iio x = U)) ∨
  (∃ (x : NNReal), (Set.Ioi x = U)) ∨
  (U = univ) := by sorry
