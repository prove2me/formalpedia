-- Prove2me | Theorems.hex_c2.hex_9a.Thm_LefebvreLemmas_comb_card_even_card_subsets
-- name    : LefebvreLemmas.comb_card_even_card_subsets
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.082645+00:00
-- url     : https://prove2.me/theorems/c29a20f8-84b6-55c5-b483-049ef11db7f6
-- title:
--   Even card subsets
-- statement:
--   A set with $n+1 \ge 1$ elements has exactly $2^{n}$ subsets of even cardinality.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_card_even_card_subsets (n : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin (n + 1)) => Even s.card)).card = 2 ^ n := by sorry
end LefebvreLemmas
