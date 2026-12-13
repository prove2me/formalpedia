-- Prove2me | Theorems.hex_b3.hex_75.Thm_ManjiJung2026RS_count_pos
-- name    : ManjiJung2026RS.count_pos
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:00.518881+00:00
-- url     : https://prove2.me/theorems/b37526f8-eb4f-52ca-82d1-c53696c5d49f
-- title:
--   Theorem 1: [n even] roots in (0, ∞)
-- statement:
--   For n >= 2, the number of positive roots of P_n is 1 if n is even and 0 if n is odd.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1, interval (0, ∞)

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem count_pos (n : ℕ) (hn : 2 ≤ n) :
    rootsIn (P n) (Set.Ioi 0) = if Even n then 1 else 0 := by
  sorry

end ManjiJung2026RS
