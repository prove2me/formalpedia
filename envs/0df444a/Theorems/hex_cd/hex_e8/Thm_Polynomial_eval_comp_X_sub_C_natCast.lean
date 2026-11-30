-- Prove2me | Theorems.hex_cd.hex_e8.Thm_Polynomial_eval_comp_X_sub_C_natCast
-- name    : Polynomial.eval_comp_X_sub_C_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:41.304394+00:00
-- url     : https://prove2.me/theorems/cde81ac7-c445-4b8c-840d-50a223c68f48
-- title:
--   Polynomial: eval comp X sub C nat Cast
-- statement:
--   Blueprint A04′ (polynomial lemmas): for `e ≤ t` in `ℕ`, `(p.comp (X - C e)).eval t` is the
--   value of `p` at the natural number `t - e`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L103-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L103-L105

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]

theorem Polynomial.eval_comp_X_sub_C_natCast (p : R[X]) {t e : ℕ} (h : e ≤ t) :
    (p.comp (X - C (e : R))).eval (t : R) = p.eval ((t - e : ℕ) : R) := by sorry
