-- Prove2me | Theorems.hex_aa.hex_98.Thm_Scott1980_Neighborhood_Exercise717_listGet_rtbl_gEval
-- name    : Scott1980.Neighborhood.Exercise717.listGet_rtbl_gEval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:23:32.97073+00:00
-- url     : https://prove2.me/theorems/aa98f0c7-ba2c-57ca-a3f2-03e321fdc12d
-- title:
--   Exercise717: list Get rtbl g Eval
-- statement:
--   Memo lookup, in `gEval` form: at any earlier code `w' < w`, position `w-1-w'` of the table is
--   `gEval w'`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L394-L396
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L394-L396

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)

theorem Scott1980.Neighborhood.Exercise717.listGet_rtbl_gEval {w' w : ℕ} (h : w' < w) :
    listGet (rtbl (gStep fe fU fV mIdx) w) (w - 1 - w') = gEval fe fU fV mIdx w' := by sorry
