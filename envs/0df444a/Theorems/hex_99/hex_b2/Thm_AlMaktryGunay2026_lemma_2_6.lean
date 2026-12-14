-- Prove2me | Theorems.hex_99.hex_b2.Thm_AlMaktryGunay2026_lemma_2_6
-- name    : AlMaktryGunay2026.lemma_2_6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:53.430539+00:00
-- url     : https://prove2.me/theorems/99b2080d-5413-50e8-849b-f1d5bdaddd95
-- title:
--   Lemma 2.6: powers of the nilpotent Jordan block
-- statement:
--   Over a nontrivial commutative ring, the (i, j) entry of J_n^k is 1 when j = i + k and 0 otherwise; J_n^n = 0, and J_n^k is nonzero for 0 < k < n.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Lemma 2.6

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem lemma_2_6 (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ (k : ℕ) (i j : Fin n),
      (jordanJ n R ^ k) i j = if (j : ℕ) = (i : ℕ) + k then 1 else 0) ∧
    jordanJ n R ^ n = 0 ∧ ∀ k : ℕ, 0 < k → k < n → jordanJ n R ^ k ≠ 0 := by
  sorry

end AlMaktryGunay2026
