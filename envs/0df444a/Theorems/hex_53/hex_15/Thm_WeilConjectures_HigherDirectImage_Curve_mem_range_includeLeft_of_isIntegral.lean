-- Prove2me | Theorems.hex_53.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_mem_range_includeLeft_of_isIntegral
-- name    : WeilConjectures.HigherDirectImage.Curve.mem_range_includeLeft_of_isIntegral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:33.591144+00:00
-- url     : https://prove2.me/theorems/531560c6-5214-5491-a3eb-b85c84f8f36a
-- title:
--   A smooth algebra over an integrally closed domain is integrally closed in its generic fibre
-- statement:
--   Let $R$ be an integrally closed domain with fraction field $K$ and $C$ a smooth $R$-algebra. Every element of $C\otimes_RK$ integral over $C$ is of the form $c\otimes1$.
-- source:
--   Standard (smooth algebras over a normal domain are normal). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct nonZeroDivisors
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]

theorem WeilConjectures.HigherDirectImage.Curve.mem_range_includeLeft_of_isIntegral {x : C ⊗[R] K} (hx : IsIntegral C x) :
    ∃ c : C, c ⊗ₜ[R] (1 : K) = x := by sorry
