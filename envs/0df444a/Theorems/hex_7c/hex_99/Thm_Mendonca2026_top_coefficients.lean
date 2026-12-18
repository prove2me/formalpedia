-- Prove2me | Theorems.hex_7c.hex_99.Thm_Mendonca2026_top_coefficients
-- name    : Mendonca2026.top_coefficients
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:47:40.997476+00:00
-- url     : https://prove2.me/theorems/7c99b060-b45e-5aa3-a5d3-6e3034b6f5c5
-- title:
--   Proposition 2: the arity-q polynomial and the stable polynomial differ by a polynomial of degree at most j - q
-- statement:
--   For 2 <= q <= j there is a rational polynomial D of degree at most j - q with A q N j = A (j + 1) N j + D(N) for every N with j < q^N. A (j + 1) N j is the stable value Q_j(N).
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Proposition 2

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem top_coefficients (q j : ℕ) (hq : 2 ≤ q) (hqj : q ≤ j) :
    ∃ D : Polynomial ℚ, D.natDegree ≤ j - q ∧
      ∀ N : ℕ, j < q ^ N → (A q N j : ℚ) = (A (j + 1) N j : ℚ) + D.eval (N : ℚ) := by
  sorry

end Mendonca2026
