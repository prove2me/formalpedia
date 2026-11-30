-- Prove2me | Theorems.hex_84.hex_a9.Thm_Nikodym_LowerBound_exists_eq_add_smul_of_liftPt_eq
-- name    : Nikodym.LowerBound.exists_eq_add_smul_of_liftPt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:52:27.402849+00:00
-- url     : https://prove2.me/theorems/84a99cf9-4de3-53c1-83e1-1aa1c9746b47
-- title:
--   Lower Bound: exists eq add smul of lift Pt eq
-- statement:
--   Blueprint F04: if the `K`-line through `ι(b)` with direction `ι(v)` (with `v ≠ 0`) passes
--   through `ι(x)`, then the parameter lies in `F`: `x = b + a • v` for some `a : F`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L401-L411
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L401-L411

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
variable {K}

theorem Nikodym.LowerBound.exists_eq_add_smul_of_liftPt_eq {b v x : Fin d → F} (hv : v ≠ 0) {a : K}
    (h : liftPt x = liftPt b + a • liftPt (K := K) v) : ∃ a : F, x = b + a • v := by sorry
