-- Prove2me | Theorems.hex_a9.hex_b5.Thm_AlMaktryGunay2026_lemma_3_1
-- name    : AlMaktryGunay2026.lemma_3_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:14.978262+00:00
-- url     : https://prove2.me/theorems/a9b53ac3-9b53-5a3f-8231-9857671844ac
-- title:
--   Lemma 3.1: the minimal polynomial of aI + J_n is (x - a)^n
-- statement:
--   Over a field F, for n ≥ 1 and a in F, the minimal polynomial of the matrix aI + J_n is (x - a)^n.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Lemma 3.1

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem lemma_3_1 (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) (a : F) :
    minpoly F (algebraMap F (Matrix (Fin n) (Fin n) F) a + jordanJ n F) = (X - C a) ^ n := by
  sorry

end AlMaktryGunay2026
