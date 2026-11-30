-- Prove2me | Theorems.hex_a5.hex_56.Thm_Nikodym_LowerBound_liftPt_injective
-- name    : Nikodym.LowerBound.liftPt_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:57:22.391059+00:00
-- url     : https://prove2.me/theorems/a556b064-5809-5fc7-ae71-c9833e6ea5a1
-- title:
--   Lower Bound: lift Pt injective
-- statement:
--   Blueprint F04: `liftPt` is injective, since `algebraMap F K` is a field homomorphism.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L387-L390
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L387-L390

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)

theorem Nikodym.LowerBound.liftPt_injective : Function.Injective (liftPt (K := K) (d := d) (F := F)) := by sorry
