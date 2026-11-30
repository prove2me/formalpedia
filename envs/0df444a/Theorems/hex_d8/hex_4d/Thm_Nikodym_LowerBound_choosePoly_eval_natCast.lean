-- Prove2me | Theorems.hex_d8.hex_4d.Thm_Nikodym_LowerBound_choosePoly_eval_natCast
-- name    : Nikodym.LowerBound.choosePoly_eval_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:37.913522+00:00
-- url     : https://prove2.me/theorems/d84d8508-f25f-506b-98b3-bd57461eae11
-- title:
--   Lower Bound: choose Poly eval nat Cast
-- statement:
--   Blueprint A03: `(choosePoly d).eval t = (t + d).choose d` for `t : ℕ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L235-L241
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L235-L241

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.choosePoly_eval_natCast (d t : ℕ) :
    (choosePoly d).eval (t : ℚ) = ((t + d).choose d : ℚ) := by sorry
