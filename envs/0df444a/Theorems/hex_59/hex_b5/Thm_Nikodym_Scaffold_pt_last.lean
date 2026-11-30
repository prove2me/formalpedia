-- Prove2me | Theorems.hex_59.hex_b5.Thm_Nikodym_Scaffold_pt_last
-- name    : Nikodym.Scaffold.pt_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:10:00.520292+00:00
-- url     : https://prove2.me/theorems/59b53d7b-6f1f-5aef-af2a-97465df34b1f
-- title:
--   Scaffold: pt last
-- statement:
--   Blueprint T01: the last coordinate of `pt`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L67-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L67-L68

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}

theorem Nikodym.Scaffold.pt_last (a w : Fin k → R) : pt φ n q k a w (Fin.last k) = φ (base n q k w) := by sorry
