-- Prove2me | Theorems.hex_d8.hex_03.Thm_Nikodym_LowerBound_liftPt_add
-- name    : Nikodym.LowerBound.liftPt_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:21:19.780468+00:00
-- url     : https://prove2.me/theorems/d8036015-aea7-5a6f-9817-e326a15aeafe
-- title:
--   Lower Bound: lift Pt add
-- statement:
--   Blueprint F04: `liftPt` is additive.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L370-L372
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L370-L372

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)

theorem Nikodym.LowerBound.liftPt_add (x y : Fin d → F) : liftPt (K := K) (x + y) = liftPt x + liftPt y := by sorry
