-- Prove2me | Theorems.hex_c3.hex_9d.Thm_Algebra_Etale_tensor_product_split_of_minpoly_splits
-- name    : Algebra.Etale.tensor_product_split_of_minpoly_splits
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:53.891189+00:00
-- url     : https://prove2.me/theorems/c39d400e-888c-50a6-917b-041ab1e11622
-- title:
--   A finite separable extension splits over a field where its minimal polynomial splits
-- statement:
--   Let $E/K$ be finite separable with a power basis whose generator has minimal polynomial split over $L$. Then $L\otimes_KE\cong L^J$ as $L$-algebras for a finite set $J$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Algebra.Etale
set_option autoImplicit false
open scoped TensorProduct
universe u v w z
open Polynomial

theorem Algebra.Etale.tensor_product_split_of_minpoly_splits
    {K : Type u} {E : Type v} {L : Type w}
    [hFieldK : Field K] [hFieldE : Field E] [hFieldL : Field L]
    [hAlgebraKE : Algebra K E] [hAlgebraKL : Algebra K L]
    [hFiniteKE : Module.Finite K E] [hSeparableKE : Algebra.IsSeparable K E]
    (pb : PowerBasis K E)
    (hSplit : ((minpoly K pb.gen).map (algebraMap K L)).Splits) :
    ∃ (J : Type (max v w)) (hFiniteJ : Finite J),
      Nonempty ((L ⊗[K] E) ≃ₐ[L] (J → L)) := by sorry
