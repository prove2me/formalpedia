-- Prove2me | Theorems.hex_9b.hex_6e.Thm_Polynomial_eventually_eval_natCast_neg_of_leadingCoeff_neg
-- name    : Polynomial.eventually_eval_natCast_neg_of_leadingCoeff_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:39.832648+00:00
-- url     : https://prove2.me/theorems/9b6e9fd5-85d3-4bc4-ab12-10ee4daa1c0c
-- title:
--   Polynomial: eventually eval nat Cast neg of leading Coeff neg
-- statement:
--   Blueprint A04′ (polynomial lemmas): a rational polynomial with negative leading coefficient
--   is negative at all large natural numbers.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L39-L48
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L39-L48

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem Polynomial.eventually_eval_natCast_neg_of_leadingCoeff_neg {p : ℚ[X]} (hp : p.leadingCoeff < 0) :
    ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) < 0 := by sorry
