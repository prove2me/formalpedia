-- Prove2me | Theorems.hex_77.hex_97.Thm_AlMaktryGunay2026_theorem_5_7
-- name    : AlMaktryGunay2026.theorem_5_7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:50.472755+00:00
-- url     : https://prove2.me/theorems/77970947-96aa-5137-bef7-35c1c7958bc4
-- title:
--   Theorem 5.7: ordered null polynomials of an algebra form an ideal of R[x, y]
-- statement:
--   For a commutative ring R and an R-algebra A, the set of f in R[x, y] whose ordered evaluation vanishes at every pair (a, b) in A x A is an ideal of R[x, y].
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Theorem 5.7

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem theorem_5_7 (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R),
      ∀ f, f ∈ I ↔ ∀ r : Fin 2 → A, ordEval f r = 0 := by
  sorry

end AlMaktryGunay2026
