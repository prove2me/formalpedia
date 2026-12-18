-- Prove2me | Theorems.hex_c3.hex_7c.Thm_Han2026Stern_thm_second
-- name    : Han2026Stern.thm_second
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:15:49.57449+00:00
-- url     : https://prove2.me/theorems/c37cf1a8-1a6b-5ec3-abc3-9f5058910544
-- title:
--   Theorem 1.2: the Hankel determinants of the Stern-like sequence are nonzero, with valuation n - 2 or n - 1 by n mod 4
-- statement:
--   For every n >= 1 the Hankel determinant of the Stern-like sequence is nonzero; for n >= 2 its 2-adic valuation is n - 2 when n is 2 or 3 modulo 4 and n - 1 when n is 0 or 1 modulo 4.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Theorem 1.2 (th:second)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem thm_second (n : ℕ) (hn : 1 ≤ n) :
    hankel sternLike n ≠ 0 ∧
      (2 ≤ n → padicValInt 2 (hankel sternLike n) =
        if n % 4 = 2 ∨ n % 4 = 3 then n - 2 else n - 1) := by
  sorry

end Han2026Stern
