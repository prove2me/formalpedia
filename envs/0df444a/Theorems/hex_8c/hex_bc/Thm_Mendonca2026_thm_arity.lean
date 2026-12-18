-- Prove2me | Theorems.hex_8c.hex_bc.Thm_Mendonca2026_thm_arity
-- name    : Mendonca2026.thm_arity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:24:51.328504+00:00
-- url     : https://prove2.me/theorems/8cbce268-3ee3-5ee2-bafb-98f158712614
-- title:
--   Theorem 2: for fixed defect j, A_N^(q)(j) is an integer-valued polynomial in N of degree j - 1 with leading coefficient E_(j-1)/(j-1)!
-- statement:
--   For q >= 2 and j >= 1 there is a rational polynomial P of degree j - 1 with leading coefficient E_(j-1)/(j-1)! that maps integers to integers and satisfies A q N j = P(N) for every depth N with j < q^N.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Theorem 2 (arity theorem)

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem thm_arity (q j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) :
    ∃ P : Polynomial ℚ, P.natDegree = j - 1 ∧
      P.leadingCoeff = (zigzag (j - 1) : ℚ) / ((j - 1).factorial : ℚ) ∧
      (∀ N : ℕ, j < q ^ N → (A q N j : ℚ) = P.eval (N : ℚ)) ∧
      (∀ n : ℤ, ∃ m : ℤ, P.eval (n : ℚ) = m) := by
  sorry

end Mendonca2026
