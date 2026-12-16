-- Prove2me | Theorems.hex_61.hex_be.Thm_Pankov2026_fano_P
-- name    : Pankov2026.fano_P
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:32:53.403802+00:00
-- url     : https://prove2.me/theorems/61bec9f7-8ac4-51cf-8e6d-08f36e132841
-- title:
--   Example 9, Fig. 1(a): the Fano plane P
-- statement:
--   Three points of {1, ..., 7} form a line of P (distinct and in no support of a non-zero vector of S_3) iff they are one of 127, 136, 145, 235, 246, 347, 567.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Example 9 and Fig. 1(a)

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem fano_P (B : Finset (Finset (Fin 7)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan rowsS3, x ≠ 0 ∧ supp x = b) (i j t : Fin 7) :
    IsDualLineTriple B i j t ↔
      ({i, j, t} : Finset (Fin 7)) ∈ ({{0, 1, 6}, {0, 2, 5}, {0, 3, 4}, {1, 2, 4}, {1, 3, 5},
        {2, 3, 6}, {4, 5, 6}} : Finset (Finset (Fin 7))) := by
  sorry

end Pankov2026
