-- Prove2me | Theorems.hex_5c.hex_0c.Thm_AfifurrahmanWicaksono2026_prp_kx
-- name    : AfifurrahmanWicaksono2026.prp_kx
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:58.870374+00:00
-- url     : https://prove2.me/theorems/5c0c957e-733b-52c8-b7bb-1cd02fc02749
-- title:
--   Proposition 2.4: the sum of x over k x^2 <= X
-- statement:
--   sum_{k x^2 <= X} x = (1/2) X log X + (3 gamma/2 - 1/2) X + O(X^{2/3}).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Proposition 2.4

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem prp_kx :
    ∃ C₀ : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |(sumKX X : ℝ) - (1 / 2 * X * Real.log X + (3 / 2 * γ - 1 / 2) * X)|
          ≤ C₀ * (X : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

end AfifurrahmanWicaksono2026
