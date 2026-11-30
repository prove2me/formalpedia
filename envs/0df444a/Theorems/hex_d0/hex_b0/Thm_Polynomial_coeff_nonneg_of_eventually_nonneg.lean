-- Prove2me | Theorems.hex_d0.hex_b0.Thm_Polynomial_coeff_nonneg_of_eventually_nonneg
-- name    : Polynomial.coeff_nonneg_of_eventually_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:49.983142+00:00
-- url     : https://prove2.me/theorems/d0b0a06b-fe4d-462f-be35-5180d5123dbb
-- title:
--   Polynomial: coeff nonneg of eventually nonneg
-- statement:
--   Blueprint A04′ (polynomial lemmas): if `natDegree p ≤ n` and `p (t) ≥ 0` for all large
--   `t : ℕ`, then `0 ≤ p.coeff n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L52-L60
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L52-L60

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem Polynomial.coeff_nonneg_of_eventually_nonneg {p : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (h : ∀ᶠ t : ℕ in atTop, 0 ≤ p.eval (t : ℚ)) : 0 ≤ p.coeff n := by sorry
