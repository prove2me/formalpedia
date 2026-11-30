-- Prove2me | Theorems.hex_a8.hex_6d.Thm_Scott1980_Neighborhood_Exercise516_mergeVal_snd_false
-- name    : Scott1980.Neighborhood.Exercise516.mergeVal_snd_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:10:31.132627+00:00
-- url     : https://prove2.me/theorems/a86db07b-9d9d-5410-9adc-2fd3de08a8ba
-- title:
--   Exercise516: merge Val snd false
-- statement:
--   The second (total/partial-flag) component of an interleaving with a partial first input is always
--   `false`: a partial input keeps the output partial.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L69-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L69-L72

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.mergeVal_snd_false : ∀ (σ τ : Str) (b₁ : Bool), (mergeVal σ false τ b₁).2 = false
  := by sorry
