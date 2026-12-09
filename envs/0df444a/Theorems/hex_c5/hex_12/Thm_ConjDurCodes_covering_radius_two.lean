-- Prove2me | Theorems.hex_c5.hex_12.Thm_ConjDurCodes_covering_radius_two
-- name    : ConjDurCodes.covering_radius_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:11:48.972945+00:00
-- url     : https://prove2.me/theorems/c5120d98-205b-53c0-90f0-c518ff08de02
-- title:
--   Covering radius of extended Hamming codes
-- statement:
--   ## Target
--
--   For every $m \ge 3$, every syndrome is realized by a pattern of weight at most $2$, and some syndrome requires weight exactly $2$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_1f.hex_ba.Def_conj_dur_codes

namespace ConjDurCodes
theorem covering_radius_two (m : ℕ) (hm : 3 ≤ m) :
    (∀ s : Fin (m + 1) → ZMod 2, ∃ p : Fin (2 ^ m) → Bool,
      weight m p ≤ 2 ∧ syndrome m p = s) ∧
    (∃ s : Fin (m + 1) → ZMod 2, ∀ p : Fin (2 ^ m) → Bool,
      weight m p ≤ 1 → syndrome m p ≠ s) := by
  sorry
end ConjDurCodes
