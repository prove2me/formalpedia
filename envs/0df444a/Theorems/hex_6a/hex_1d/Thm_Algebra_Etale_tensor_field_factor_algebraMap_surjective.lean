-- Prove2me | Theorems.hex_6a.hex_1d.Thm_Algebra_Etale_tensor_field_factor_algebraMap_surjective
-- name    : Algebra.Etale.tensor_field_factor_algebraMap_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:53.714125+00:00
-- url     : https://prove2.me/theorems/6a1d000f-1933-52ce-9d27-7cbd46eb6751
-- title:
--   Field quotients of $L\otimes_KE$ are $L$ when the minimal polynomial splits
-- statement:
--   Let $E/K$ have a power basis whose generator has minimal polynomial split over $L$, and $q:L\otimes_KE\to T$ a surjective $L$-algebra map to a field. Then $L\to T$ is surjective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Algebra.Etale
set_option autoImplicit false
open scoped TensorProduct
universe u v w z
open Polynomial

theorem Algebra.Etale.tensor_field_factor_algebraMap_surjective
    {K : Type u} {E : Type v} {L : Type w} {T : Type z}
    [hFieldK : Field K] [hFieldE : Field E]
    [hFieldL : Field L] [hFieldT : Field T]
    [hAlgebraKE : Algebra K E] [hAlgebraKL : Algebra K L]
    [hAlgebraLT : Algebra L T] [hAlgebraKT : Algebra K T]
    [hTower : IsScalarTower K L T]
    (pb : PowerBasis K E)
    (hSplit : ((minpoly K pb.gen).map (algebraMap K L)).Splits)
    (q : L ⊗[K] E →ₐ[L] T) (hq : Function.Surjective q) :
    Function.Surjective (algebraMap L T) := by sorry
