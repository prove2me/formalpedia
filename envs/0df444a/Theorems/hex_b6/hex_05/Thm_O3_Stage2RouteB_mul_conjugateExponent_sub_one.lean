-- Prove2me | Theorems.hex_b6.hex_05.Thm_O3_Stage2RouteB_mul_conjugateExponent_sub_one
-- name    : O3.Stage2RouteB.mul_conjugateExponent_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:19:10.735801+00:00
-- url     : https://prove2.me/theorems/b6050051-69d8-52f2-987a-061fa1e38f17
-- title:
--   Stage2 Route B: mul conjugate Exponent sub one
-- statement:
--   The Stage2 Route B construction uses the mul conjugate Exponent sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage2RouteB.lean#L273-L277
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage2RouteB.lean#L273-L277

import Definitions.hex_56.hex_bd.Def_O3_Geometry
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
set_option autoImplicit true
open scoped BigOperators
open O3 O3.Stage2RouteB

theorem O3.Stage2RouteB.mul_conjugateExponent_sub_one {p : ℝ} (hp : 1 < p) :
    (p - 1) * conjugateExponent p = p := by sorry
