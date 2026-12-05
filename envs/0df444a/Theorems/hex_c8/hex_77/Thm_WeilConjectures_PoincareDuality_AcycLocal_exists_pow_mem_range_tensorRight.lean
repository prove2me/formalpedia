-- Prove2me | Theorems.hex_c8.hex_77.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_pow_mem_range_tensorRight
-- name    : WeilConjectures.PoincareDuality.AcycLocal.exists_pow_mem_range_tensorRight
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:33.476621+00:00
-- url     : https://prove2.me/theorems/c8777cde-9d1d-57cb-a81f-6a680f30504b
-- title:
--   Purely inseparable extensions and tensor products
-- statement:
--   For $K_1/K$ purely inseparable of exponent $q$, every element of $B\otimes_AK_1$ has a $q$-power in the image of $B\otimes_AK$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale
variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

theorem WeilConjectures.PoincareDuality.AcycLocal.exists_pow_mem_range_tensorRight [IsPurelyInseparable K K₁] (q : ℕ) [ExpChar K q]
    (z : letI := φ.toAlgebra; letI := ((algebraMap K K₁).comp φ).toAlgebra; B ⊗[A] K₁) :
    ∃ m, z ^ q ^ m ∈ (tensorRight B φ K₁).range := by sorry
