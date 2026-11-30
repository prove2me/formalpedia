-- Prove2me | Theorems.hex_75.hex_4d.Thm_Polynomial_natDegree_le_of_eventually_between
-- name    : Polynomial.natDegree_le_of_eventually_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:40.232068+00:00
-- url     : https://prove2.me/theorems/754d755b-5c4f-41dd-992c-18539f6c7140
-- title:
--   Polynomial: nat Degree le of eventually between
-- statement:
--   Blueprint A04′ (polynomial lemmas): a polynomial eventually sandwiched (along `ℕ`) between
--   two polynomials of `natDegree ≤ n` has `natDegree ≤ n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L74-L89
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L74-L89

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter

theorem Polynomial.natDegree_le_of_eventually_between {p q₁ q₂ : ℚ[X]} {n : ℕ} (h₁ : q₁.natDegree ≤ n)
    (h₂ : q₂.natDegree ≤ n)
    (h : ∀ᶠ t : ℕ in atTop, q₁.eval (t : ℚ) ≤ p.eval (t : ℚ) ∧ p.eval (t : ℚ) ≤ q₂.eval (t : ℚ)) :
    p.natDegree ≤ n := by sorry
