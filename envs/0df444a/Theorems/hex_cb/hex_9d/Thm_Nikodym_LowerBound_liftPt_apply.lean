-- Prove2me | Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
-- name    : Nikodym.LowerBound.liftPt_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:14:53.09006+00:00
-- url     : https://prove2.me/theorems/cb9d3c77-bec9-4af4-8d83-09097329c7cc
-- title:
--   Lower Bound: lift Pt apply
-- statement:
--   Blueprint F04: `liftPt x i = algebraMap F K (x i)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L366-L367
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L366-L367

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)

theorem Nikodym.LowerBound.liftPt_apply (x : Fin d → F) (i : Fin d) : liftPt (K := K) x i = algebraMap F K (x i) := by sorry

attribute [defeq] Nikodym.LowerBound.liftPt_apply
