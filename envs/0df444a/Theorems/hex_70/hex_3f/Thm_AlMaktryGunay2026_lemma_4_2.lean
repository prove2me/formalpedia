-- Prove2me | Theorems.hex_70.hex_3f.Thm_AlMaktryGunay2026_lemma_4_2
-- name    : AlMaktryGunay2026.lemma_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:13.397945+00:00
-- url     : https://prove2.me/theorems/703fd6a4-84be-599f-929a-f87a06296153
-- title:
--   Lemma 4.2: permutation polynomials of the dual numbers R[ε]
-- statement:
--   For a commutative ring R, f permutes R[ε] (ε^2 = 0) if and only if f permutes R and f'(r) is a unit for every r in R.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Lemma 4.2

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem lemma_4_2 (R : Type*) [CommRing R] (f : R[X]) :
    Function.Bijective (fun u : DualNumber R => aeval u f) ↔
      Function.Bijective (fun r : R => f.eval r) ∧ ∀ r : R, IsUnit (f.derivative.eval r) := by
  sorry

end AlMaktryGunay2026
