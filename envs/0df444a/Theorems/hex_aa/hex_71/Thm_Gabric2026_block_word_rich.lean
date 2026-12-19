-- Prove2me | Theorems.hex_aa.hex_71.Thm_Gabric2026_block_word_rich
-- name    : Gabric2026.block_word_rich
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:26:20.415283+00:00
-- url     : https://prove2.me/theorems/aa71f4d8-f446-5cd0-9f07-9b6ff321fe86
-- title:
--   Section 3.3: the block word w_1 w_2 ... w_{k-1} is rich
-- statement:
--   If x_1, ..., x_{k-1} are admissible binary words and w_i replaces 0 by i and 1 by i+1 in x_i, then w_1 w_2 ... w_{k-1} is rich.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 3.3

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem block_word_rich (k : ℕ) (x : Fin (k - 1) → List (Fin 2)) (hx : ∀ i, Admissible (x i)) :
    IsRich ((List.finRange (k - 1)).flatMap (fun i => (x i).map (fun a => (i : ℕ) + (a : ℕ)))) := by
  sorry

end Gabric2026
