-- Prove2me | Theorems.hex_93.hex_e5.Thm_Han2026Stern_thm_intro
-- name    : Han2026Stern.thm_intro
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:14:51.398612+00:00
-- url     : https://prove2.me/theorems/93e5362b-766d-5633-81f3-66284316b3ff
-- title:
--   Theorem 1.1: H_n of Stern's sequence is nonzero for n >= 2, with 2-adic valuation n - 1 if n = 1 mod 4 and n - 2 otherwise
-- statement:
--   For every n >= 2 the Hankel determinant det(s(i+j)) of order n is nonzero, and its 2-adic valuation equals n - 1 when n is 1 modulo 4 and n - 2 otherwise.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Theorem 1.1 (th:intro)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem thm_intro (n : ℕ) (hn : 2 ≤ n) :
    hankel stern n ≠ 0 ∧
      padicValInt 2 (hankel stern n) = if n % 4 = 1 then n - 1 else n - 2 := by
  sorry

end Han2026Stern
