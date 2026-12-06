-- Prove2me | Theorems.hex_9d.hex_96.Thm_HKOT23_dyadic_estimator_exact_power_of_two
-- name    : HKOT23.dyadic_estimator_exact_power_of_two
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:22:04.146005+00:00
-- url     : https://prove2.me/theorems/9d9621c9-66bc-5445-86ff-2c4a21998ec3
-- title:
--   Exact Hermitian fixed-point estimation with a power-of-two batch
-- statement:
--   When the batch size is a power of two and each rounded projector is carried as a Gaussian-integer matrix with a common binary point, the HKOT scaled sum minus identity has an exact Gaussian-integer representation. The numerator is computed using only additions, multiplication by the known dimension plus one, and subtraction of a scaled identity. Its decoded matrix is Hermitian.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, exact binary arithmetic for the measured basis/outcome estimator.

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false

open Classical in
theorem HKOT23.dyadic_estimator_exact_power_of_two
    {d : ℕ} (f h : ℕ) (R : Fin (2^h) → Section5IntegerMatrix d)
    (hre : ∀ t i j, (R t).re i j = (R t).re j i)
    (him : ∀ t i j, (R t).im i j = -(R t).im j i) :
    let B : Section5IntegerMatrix d :=
      ⟨fun i j => ((d:ℤ)+1) * (∑ t, (R t).re i j) - if i=j then (2:ℤ)^(f+h) else 0,
       fun i j => ((d:ℤ)+1) * (∑ t, (R t).im i j)⟩
    ((2:ℂ)^(f+h))⁻¹ • B.toRational.toComplex =
      (((d:ℂ)+1)/(2:ℂ)^h) •
        (∑ t, ((2:ℂ)^f)⁻¹ • (R t).toRational.toComplex) - 1 ∧
    B.toRational.toComplex.IsHermitian := by sorry
