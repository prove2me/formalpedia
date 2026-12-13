-- Prove2me | Theorems.hex_be.hex_7a.Thm_ManjiJung2026RS_lemma_6_even
-- name    : ManjiJung2026RS.lemma_6_even
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:49.865398+00:00
-- url     : https://prove2.me/theorems/be7a0aea-9852-57fa-b164-7119fe414c93
-- title:
--   Lemma 6: exactly one positive root for even n >= 2
-- statement:
--   If n >= 2 is even, P_n has exactly one root y > 0.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Lemma 6

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem lemma_6_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    ∃! y : ℝ, 0 < y ∧ (P n).IsRoot y := by
  sorry

end ManjiJung2026RS
