-- Prove2me | Theorems.hex_68.hex_df.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_ne
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:00.584056+00:00
-- url     : https://prove2.me/theorems/68dfcbb8-dd8a-5e51-a99a-bf1a934757b1
-- title:
--   Private Family: line Ideal ne
-- statement:
--   Blueprint F05: distinct indices give distinct line ideals.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L109-L116
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L109-L116

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_ne {e f : E} (hef : e ≠ f) :
    LowerBound.lineIdeal (liftPt (K := K) (P.b e)) (liftPt (P.v e)) ≠
      LowerBound.lineIdeal (liftPt (P.b f)) (liftPt (P.v f)) := by sorry
