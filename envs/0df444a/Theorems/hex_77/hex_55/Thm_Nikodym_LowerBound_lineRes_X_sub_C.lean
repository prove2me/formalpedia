-- Prove2me | Theorems.hex_77.hex_55.Thm_Nikodym_LowerBound_lineRes_X_sub_C
-- name    : Nikodym.LowerBound.lineRes_X_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:33:52.733069+00:00
-- url     : https://prove2.me/theorems/7755c037-19d4-56a8-ae53-a0c56db64a55
-- title:
--   Lower Bound: line Res X sub C
-- statement:
--   Blueprint L01: the generator `X i - (b i + a v i)` restricts to `v i · (T - a)` on the line
--   `T ↦ b + T v`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L28-L32
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Jets.lean#L28-L32

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.lineRes_X_sub_C (b v : Fin d → K) (a : K) (i : Fin d) :
    lineRes b v (X i - C (b i + a * v i)) =
      Polynomial.C (v i) * (Polynomial.X - Polynomial.C a) := by sorry
