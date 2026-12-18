-- Prove2me | Theorems.hex_b7.hex_36.Thm_Han2026Stern_sternLike_product
-- name    : Han2026Stern.sternLike_product
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:44:05.499679+00:00
-- url     : https://prove2.me/theorems/b736daeb-1728-5937-a28a-92075420a595
-- title:
--   The Stern-like sequence is the coefficient sequence of the product prod (1 - x^(2^(k+1)) - 2 x^(3 2^k))
-- statement:
--   For every K and every n < 2^K, g(n) is the coefficient of x^n in the finite product over k < K of (1 - x^(2^(k+1)) - 2 x^(3 2^k)); the factors with k >= K do not affect these coefficients.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Theorem 1.2 and Section 4, definition of G_1

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem sternLike_product (K n : ℕ) (hn : n < 2 ^ K) :
    sternLike n = PowerSeries.coeff n
      (∏ k ∈ Finset.range K,
        (1 - PowerSeries.X ^ (2 ^ (k + 1)) - 2 * PowerSeries.X ^ (3 * 2 ^ k) : PowerSeries ℤ)) := by
  sorry

end Han2026Stern
