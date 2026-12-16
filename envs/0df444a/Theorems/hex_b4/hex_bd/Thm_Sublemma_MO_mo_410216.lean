-- Prove2me | Theorems.hex_b4.hex_bd.Thm_Sublemma_MO_mo_410216
-- name    : Sublemma.MO.mo_410216
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:14.362483+00:00
-- url     : https://prove2.me/theorems/b4bd0a4e-0a6e-5231-97a6-96ee771b6208
-- title:
--   A reducible sum of two coprime polynomial squares
-- statement:
--   In $\mathbb Q[X]$, the polynomials $X^2-2$ and $2X$ are coprime, yet $(X^2-2)^2+(2X)^2=(X^2-2X+2)(X^2+2X+2)$ with both factors nonunits.
-- source:
--   https://mathoverflow.net/questions/410216

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Polynomial

namespace Sublemma.MO
theorem mo_410216 : let X : Polynomial ℚ := Polynomial.X
    IsCoprime (X ^ 2 - 2) (2 * X) ∧
    ((X ^ 2 - 2) ^ 2 + (2 * X) ^ 2 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)) ∧
    ¬ IsUnit (X ^ 2 - 2 * X + 2) ∧ ¬ IsUnit (X ^ 2 + 2 * X + 2) := by sorry
end Sublemma.MO
