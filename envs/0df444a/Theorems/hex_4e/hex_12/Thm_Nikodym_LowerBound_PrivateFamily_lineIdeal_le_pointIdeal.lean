-- Prove2me | Theorems.hex_4e.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_le_pointIdeal
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:41:14.250157+00:00
-- url     : https://prove2.me/theorems/4e124595-0943-5e79-b90c-587a6c7f3a0c
-- title:
--   Private Family: line Ideal le point Ideal
-- statement:
--   Blueprint F05: the `e`-th line passes through the points `ι(b e + a • v e)`, `a : F`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L98-L101
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L98-L101

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_87.hex_dc.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_le_pointIdeal (e : E) (a : F) :
    P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b e + a • P.v e)) := by sorry
