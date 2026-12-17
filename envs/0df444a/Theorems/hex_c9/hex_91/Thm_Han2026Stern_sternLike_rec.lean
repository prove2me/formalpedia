-- Prove2me | Theorems.hex_c9.hex_91.Thm_Han2026Stern_sternLike_rec
-- name    : Han2026Stern.sternLike_rec
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:43:07.823423+00:00
-- url     : https://prove2.me/theorems/c991c4f1-70bf-5626-888e-27832aa948a9
-- title:
--   The Stern-like sequence satisfies g(0) = 1 and the recursion from G_1(x) = (1 - x^2 - 2x^3) G_1(x^2)
-- statement:
--   g(0) = 1 and for n >= 1, g(n) = [n even] g(n/2) - [n >= 2 even] g((n-2)/2) - 2 [n >= 3, n - 3 even] g((n-3)/2).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 4, functional equation G(x) = rho(x) G(x^2)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem sternLike_rec :
    sternLike 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → sternLike n =
      (if n % 2 = 0 then sternLike (n / 2) else 0)
      - (if 2 ≤ n ∧ n % 2 = 0 then sternLike ((n - 2) / 2) else 0)
      - 2 * (if 3 ≤ n ∧ (n - 3) % 2 = 0 then sternLike ((n - 3) / 2) else 0) := by
  sorry

end Han2026Stern
