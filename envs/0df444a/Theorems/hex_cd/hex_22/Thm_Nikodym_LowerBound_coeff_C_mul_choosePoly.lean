-- Prove2me | Theorems.hex_cd.hex_22.Thm_Nikodym_LowerBound_coeff_C_mul_choosePoly
-- name    : Nikodym.LowerBound.coeff_C_mul_choosePoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:31.463453+00:00
-- url     : https://prove2.me/theorems/cd22a8dc-ac82-56eb-9824-e783ba6a05f4
-- title:
--   Lower Bound: coeff C mul choose Poly
-- statement:
--   Blueprint A04′: the coefficient of `X ^ k` in `C Δ * choosePoly k` is `Δ / k!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L92-L94
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L92-L94

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.coeff_C_mul_choosePoly (Δ k : ℕ) :
    (C (Δ : ℚ) * choosePoly k).coeff k = (Δ : ℚ) / k.factorial := by sorry
