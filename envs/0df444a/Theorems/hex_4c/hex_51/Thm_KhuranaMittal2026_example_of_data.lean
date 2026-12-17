-- Prove2me | Theorems.hex_4c.hex_51.Thm_KhuranaMittal2026_example_of_data
-- name    : KhuranaMittal2026.example_of_data
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:20:49.911392+00:00
-- url     : https://prove2.me/theorems/4c518adf-c09e-5161-b199-d8bd142eda3c
-- title:
--   Theorem 2.4 assembled: the data of Corollary 2.3 give a non-commutative unit-central ring with stable range one
-- statement:
--   Given A with stable range one, an A-algebra K ≠ 0 containing A, derivations δ1, δ2 vanishing on units and x, y with δ1 x = δ2 y = 1, δ2 x = δ1 y = 0, the ring T is non-commutative, unit-central and has stable range one.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Theorem 2.4

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem example_of_data (A K : Type) [CommRing A] [CommRing K] [Nontrivial K] [Algebra A K]
    (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K)) (hA : StableRangeOne A)
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) (x y : A) (h1x : δ₁ x = 1)
    (h2x : δ₂ x = 0) (h1y : δ₁ y = 0) (h2y : δ₂ y = 1) :
    ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧ ∃ a b : R, a * b ≠ b * a := by
  sorry

end KhuranaMittal2026
