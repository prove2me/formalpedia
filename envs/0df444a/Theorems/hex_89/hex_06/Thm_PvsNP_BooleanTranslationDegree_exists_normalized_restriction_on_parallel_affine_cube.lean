-- Prove2me | Theorems.hex_89.hex_06.Thm_PvsNP_BooleanTranslationDegree_exists_normalized_restriction_on_parallel_affine_cube
-- name    : PvsNP.BooleanTranslationDegree.exists_normalized_restriction_on_parallel_affine_cube
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:35:54.75624+00:00
-- url     : https://prove2.me/theorems/89067708-3863-4cce-9f73-7cad1438f688
-- title:
--   Constancy on one affine flat lowers the normalized polynomial degree on parallel flats
-- statement:
--   Take a multivariate polynomial of total degree at most d+1 over a commutative ring. Restrict it along affine substitutions with the same linear parts. If one such restriction has constant value, the restriction at any other offset, after subtracting its value at a given point, is represented by a polynomial of total degree at most d.
-- source:
--   The finite difference degree bound used to transport constant polynomial sketches to a parallel input cube.

import Mathlib

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

theorem PvsNP.BooleanTranslationDegree.exists_normalized_restriction_on_parallel_affine_cube {I J R : Type} [CommRing R]
    (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (reference target : I → R) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1)
    (constant : R)
    (constancy : ∀ point : J → R,
      eval (fun i => eval point (forms i) + reference i) p = constant)
    (base : J → R) :
    ∃ q : MvPolynomial J R, q.totalDegree ≤ degree ∧
      ∀ point : J → R, eval point q =
        eval (fun i => eval point (forms i) + target i) p -
          eval (fun i => eval base (forms i) + target i) p := by sorry
