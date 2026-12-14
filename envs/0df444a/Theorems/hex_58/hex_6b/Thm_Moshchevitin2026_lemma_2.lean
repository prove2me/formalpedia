-- Prove2me | Theorems.hex_58.hex_6b.Thm_Moshchevitin2026_lemma_2
-- name    : Moshchevitin2026.lemma_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:52.884457+00:00
-- url     : https://prove2.me/theorems/586b2887-3b57-5a05-929c-8ee25e6b6439
-- title:
--   Lemma 2: 2 D_j (xi_j y - 1/2) is an odd integer and x_j >= 1/(2 D_j) for half integers y
-- statement:
--   For an even integer b >= 2, j >= -1 and y = m + 1/2 with m an integer, the number 2 D_j (xi_j y - 1/2) is an odd integer, and consequently x_j >= 1/(2 D_j).
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Lemma 2

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem lemma_2 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (j : ℤ) (hj : -1 ≤ j) (y : ℝ)
    (hy : ∃ m : ℤ, y = m + 1 / 2) :
    (∃ m : ℤ, Odd m ∧ (m : ℝ) = 2 * Dseq b j * (xi b j * y - 1 / 2)) ∧
      1 / (2 * (Dseq b j : ℝ)) ≤ xseq b j y := by
  sorry

end Moshchevitin2026
