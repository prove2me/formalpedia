-- Prove2me | Theorems.hex_83.hex_b9.Thm_Han2026Stern_prop_psi
-- name    : Han2026Stern.prop_psi
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:17:16.47081+00:00
-- url     : https://prove2.me/theorems/83b906c3-8866-5101-af70-e37630ee58a9
-- title:
--   Proposition 3.1: H_n = (-1)^(n-1) 2^(n-2) H_(n-2)(Psi) for n >= 2
-- statement:
--   For n >= 2 the Hankel determinant of Stern's sequence equals (-1)^(n-1) times 2^(n-2) times the Hankel determinant of order n - 2 of the series Psi.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Proposition 3.1 (prop:psi)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem prop_psi (n : ℕ) (hn : 2 ≤ n) :
    hankel stern n = (-1) ^ (n - 1) * 2 ^ (n - 2) * hankel psi (n - 2) := by
  sorry

end Han2026Stern
