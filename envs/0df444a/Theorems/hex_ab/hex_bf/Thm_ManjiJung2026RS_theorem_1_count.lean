-- Prove2me | Theorems.hex_ab.hex_bf.Thm_ManjiJung2026RS_theorem_1_count
-- name    : ManjiJung2026RS.theorem_1_count
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:02.391366+00:00
-- url     : https://prove2.me/theorems/abbf3595-616b-54a0-942f-134c658f3d18
-- title:
--   Theorem 1 (Doche-Mendès France conjecture): P_n has exactly A(n) real roots
-- statement:
--   For every n, the number of distinct real roots of P_n is A(n) = 2 b(n) + (n mod 2), b(n) = floor(n/2) - floor((n+1)/4).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem theorem_1_count (n : ℕ) : Set.ncard {y : ℝ | (P n).IsRoot y} = A n := by
  sorry

end ManjiJung2026RS
