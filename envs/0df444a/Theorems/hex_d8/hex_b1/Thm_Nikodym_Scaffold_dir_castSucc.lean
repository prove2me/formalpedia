-- Prove2me | Theorems.hex_d8.hex_b1.Thm_Nikodym_Scaffold_dir_castSucc
-- name    : Nikodym.Scaffold.dir_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:10:15.096485+00:00
-- url     : https://prove2.me/theorems/d8b13a97-11fb-516f-868a-016e8fd31949
-- title:
--   Scaffold: dir cast Succ
-- statement:
--   Blueprint T01: the first `k` coordinates of `dir`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L71-L73
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L71-L73

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}

theorem Nikodym.Scaffold.dir_castSucc (w : Fin k → R) (i : Fin k) :
    dir φ w (Fin.castSucc i) = φ (w i) := by sorry
