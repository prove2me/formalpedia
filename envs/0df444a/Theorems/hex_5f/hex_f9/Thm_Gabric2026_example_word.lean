-- Prove2me | Theorems.hex_5f.hex_f9.Thm_Gabric2026_example_word
-- name    : Gabric2026.example_word
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:32:20.742977+00:00
-- url     : https://prove2.me/theorems/5ff92121-d812-5c5c-a196-59edba75bfdd
-- title:
--   Section 5.2 example: w = 12322322, I_1 = {2,3}, I_2 = {5}
-- statement:
--   The word 12322322 is rich, the positions whose new longest palindromic suffix has length 1 are {2,3}, and length 2 are {5}.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 5.2

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem example_word :
    IsRich ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 1 = {2, 3} ∧
    Ipos ([0, 1, 2, 1, 1, 2, 1, 1] : List (Fin 3)) 2 = {5} := by
  sorry

end Gabric2026
