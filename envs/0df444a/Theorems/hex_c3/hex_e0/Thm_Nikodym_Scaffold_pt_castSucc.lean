-- Prove2me | Theorems.hex_c3.hex_e0.Thm_Nikodym_Scaffold_pt_castSucc
-- name    : Nikodym.Scaffold.pt_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:10:12.451085+00:00
-- url     : https://prove2.me/theorems/c3e03658-8355-4213-8912-fe4375b291e2
-- title:
--   Scaffold: pt cast Succ
-- statement:
--   Blueprint T01: the first `k` coordinates of `pt`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L62-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L62-L64

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}

theorem Nikodym.Scaffold.pt_castSucc (a w : Fin k → R) (i : Fin k) :
    pt φ n q k a w (Fin.castSucc i) = φ (a i) := by sorry
