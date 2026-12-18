-- Prove2me | Theorems.hex_8f.hex_d1.Thm_Han2026Stern_thm_A
-- name    : Han2026Stern.thm_A
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:16:28.360482+00:00
-- url     : https://prove2.me/theorems/8fd1c2a2-4c07-5ba2-a167-806c52c55056
-- title:
--   Theorem 3.4: Theorem 1.1 for n not congruent to 1 mod 4 (valuation n - 2)
-- statement:
--   For n >= 2 with n not 1 modulo 4, H_n is nonzero with 2-adic valuation n - 2. This is the part obtained by reduction modulo 2.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Theorem 3.4 (th:A)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem thm_A (n : ℕ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 1) :
    hankel stern n ≠ 0 ∧ padicValInt 2 (hankel stern n) = n - 2 := by
  sorry

end Han2026Stern
