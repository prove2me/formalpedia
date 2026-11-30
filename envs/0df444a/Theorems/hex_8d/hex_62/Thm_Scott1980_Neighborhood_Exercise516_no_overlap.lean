-- Prove2me | Theorems.hex_8d.hex_62.Thm_Scott1980_Neighborhood_Exercise516_no_overlap
-- name    : Scott1980.Neighborhood.Exercise516.no_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:22:05.980148+00:00
-- url     : https://prove2.me/theorems/8d6285a0-492a-572a-98be-4e2a1595766f
-- title:
--   Exercise516: no overlap
-- statement:
--   **Overlap-freeness of the Thue–Morse sequence** (Scott 1981, PRG-19; Thue 1912). No overlap
--   exists at any offset and period.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L73-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L73-L169

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.no_overlap (p : ℕ) : ∀ i, ¬ Overlap i p := by sorry
