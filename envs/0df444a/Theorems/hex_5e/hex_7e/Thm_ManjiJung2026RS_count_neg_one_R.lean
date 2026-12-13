-- Prove2me | Theorems.hex_5e.hex_7e.Thm_ManjiJung2026RS_count_neg_one_R
-- name    : ManjiJung2026RS.count_neg_one_R
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:50.578269+00:00
-- url     : https://prove2.me/theorems/5e7e3bfc-be22-59ee-8e2a-4281dca99a83
-- title:
--   Theorem 1: K roots in (-1, R)
-- statement:
--   For n >= 2, the number of roots of P_n in (-1, R) is K = ceil(q) - 1.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Theorem 1, interval (-1, R)

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem count_neg_one_R (n : ℕ) (hn : 2 ≤ n) : (rootsIn (P n) (Set.Ioo (-1) R) : ℤ) = K n := by
  sorry

end ManjiJung2026RS
