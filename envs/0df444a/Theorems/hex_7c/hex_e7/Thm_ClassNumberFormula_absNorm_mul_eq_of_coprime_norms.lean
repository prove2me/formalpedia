-- Prove2me | Theorems.hex_7c.hex_e7.Thm_ClassNumberFormula_absNorm_mul_eq_of_coprime_norms
-- name    : ClassNumberFormula.absNorm_mul_eq_of_coprime_norms
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T12:12:19.037056+00:00
-- url     : https://prove2.me/theorems/7ce70333-60b9-560e-81a5-a44310239c73
-- title:
--   Norm of a product is the product of norms
-- statement:
--   For ideals $I,J$ of the ring of integers of a number field,
--
--   $$
--   N(IJ)=N(I)\,N(J).
--   $$
--
--   This is the multiplicativity of the absolute ideal norm (Mathlib: `map_mul Ideal.absNorm`).
--
--   **Formalization Note** Instantiates the bundled monoid-with-zero homomorphism.
-- source:
--   CNF e9; CRT/UFD ideal norms; hexagon:2611.01108v1; Mathlib Ideal.absNorm map_mul

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem absNorm_mul_eq_of_coprime_norms (K : Type*) [Field K] [NumberField K]
    (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J := by sorry

end ClassNumberFormula
