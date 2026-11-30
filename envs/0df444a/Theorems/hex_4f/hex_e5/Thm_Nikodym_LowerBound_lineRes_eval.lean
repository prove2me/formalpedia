-- Prove2me | Theorems.hex_4f.hex_e5.Thm_Nikodym_LowerBound_lineRes_eval
-- name    : Nikodym.LowerBound.lineRes_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:00.617184+00:00
-- url     : https://prove2.me/theorems/4fe5cdc7-5c8e-5fca-9c01-36fc26f4af66
-- title:
--   Lower Bound: line Res eval
-- statement:
--   Blueprint F04: `(res_{b,v} f)(a) = f(b + a v)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L267-L275
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L267-L275

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineRes_eval (f : MvPolynomial (Fin d) K) (a : K) :
    (lineRes b v f).eval a = eval (b + a • v) f := by sorry
