-- Prove2me | Theorems.hex_b9.hex_83.Thm_Nikodym_Scaffold_ptFamily_castSucc
-- name    : Nikodym.Scaffold.ptFamily_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:13:50.533109+00:00
-- url     : https://prove2.me/theorems/b983bd85-a879-5ae5-96ef-a3140946e4f9
-- title:
--   Scaffold: pt Family cast Succ
-- statement:
--   Blueprint T01: the first `k` factors of `ptFamily`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L97-L99
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L97-L99

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R F : Type*} [CommRing R] [Field F]
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]

theorem Nikodym.Scaffold.ptFamily_castSucc (A : Finset R) (B : Finset (Fin k → R)) (i : Fin k) :
    ptFamily φ n q k A B (Fin.castSucc i) = A.image φ := by sorry
