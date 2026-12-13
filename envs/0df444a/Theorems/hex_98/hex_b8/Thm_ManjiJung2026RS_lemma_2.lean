-- Prove2me | Theorems.hex_98.hex_b8.Thm_ManjiJung2026RS_lemma_2
-- name    : ManjiJung2026RS.lemma_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:56.871306+00:00
-- url     : https://prove2.me/theorems/98b8fd2e-a98c-57d3-8cb0-67d15b72182d
-- title:
--   Lemma 2: Chebyshev form of P_n for y < 0
-- statement:
--   For y < 0, with t = √(-2y) and x = (1 - y)/t, P_n(y) = t^n (S_n(x) - t S_{n-1}(x)), where S_n are the Chebyshev polynomials of the second kind (S_{-1} = 0).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Lemma 2

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem lemma_2 (n : ℕ) (y : ℝ) (hy : y < 0) :
    (P n).eval y = Real.sqrt (-2 * y) ^ n *
      ((Chebyshev.S ℝ n).eval ((1 - y) / Real.sqrt (-2 * y)) -
        Real.sqrt (-2 * y) * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval ((1 - y) / Real.sqrt (-2 * y))) := by
  sorry

end ManjiJung2026RS
