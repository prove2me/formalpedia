-- Prove2me | Theorems.hex_55.hex_ab.Thm_Nikodym_LowerBound_finrank_quotient_pointIdeal_pow
-- name    : Nikodym.LowerBound.finrank_quotient_pointIdeal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:50:16.646598+00:00
-- url     : https://prove2.me/theorems/55ab66c8-95a3-59c6-b66e-3f710990db8a
-- title:
--   Lower Bound: finrank quotient point Ideal pow
-- statement:
--   Blueprint F03: for `r ≥ 1`, `dim_K (P_d ⧸ 𝔪ₓ ^ r) = (r - 1 + d).choose d`: translation to the
--   origin identifies `P_d ⧸ 𝔪ₓ ^ r` with the span of the monomials of degree `< r`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L328-L332
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L328-L332

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.finrank_quotient_pointIdeal_pow {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank K (MvPolynomial (Fin d) K ⧸ pointIdeal x ^ r) = (r - 1 + d).choose d := by sorry
