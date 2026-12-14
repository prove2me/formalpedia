-- Prove2me | Theorems.hex_9c.hex_56.Thm_AlMaktryGunay2026_lemma_4_1
-- name    : AlMaktryGunay2026.lemma_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:00.919484+00:00
-- url     : https://prove2.me/theorems/9c56a5ab-e4d3-5281-9659-ff0e2abbc0c4
-- title:
--   Lemma 4.1: the diagonal of f(A) for upper triangular A
-- statement:
--   For an upper triangular matrix A over a commutative ring and any polynomial f, the diagonal entry (i, i) of f(A) is f(A_ii).
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Lemma 4.1

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem lemma_4_1 (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : A ∈ Ut n R) (f : R[X]) (i : Fin n) : (aeval A f) i i = f.eval (A i i) := by
  sorry

end AlMaktryGunay2026
