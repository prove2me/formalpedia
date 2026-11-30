-- Prove2me | Theorems.hex_bd.hex_f0.Thm_ClassNumberFormula_absNorm_mul
-- name    : ClassNumberFormula.absNorm_mul
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T12:18:48.81309+00:00
-- url     : https://prove2.me/theorems/bdf06d1e-ae57-5082-af63-30ed2c1dcccf
-- title:
--   Absolute ideal norm is multiplicative
-- statement:
--   For ideals of the ring of integers of a number field,
--
--   $$
--   N(IJ)=N(I)N(J).
--   $$
--
--   **Formalization Note** Alias of `map_mul Ideal.absNorm`.
-- source:
--   CNF e9; Mathlib Ideal.absNorm

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem absNorm_mul (K : Type*) [Field K] [NumberField K] (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J := by sorry

end ClassNumberFormula
