-- Prove2me | Theorems.hex_98.hex_b3.Thm_Gadjev2026Hardy_thm_lower
-- name    : Gadjev2026Hardy.thm_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:58.031164+00:00
-- url     : https://prove2.me/theorems/98b3252d-7bf2-5a72-8b20-4251401200f0
-- title:
--   Theorem 1.2(i), lower estimate: q^p - c1/ln^2 n <= d_n(p)
-- statement:
--   For p > 2 there is c1 > 0 such that q^p - c1/ln^2 n <= d_n(p) for every n >= 2.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Theorem 1.2(i)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem thm_lower {p : ℝ} (hp : 2 < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n →
      conjExp p ^ p - c₁ / Real.log n ^ 2 ≤ dConst p n := by
  sorry

end Gadjev2026Hardy
