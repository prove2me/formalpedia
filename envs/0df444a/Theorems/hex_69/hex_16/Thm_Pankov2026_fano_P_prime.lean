-- Prove2me | Theorems.hex_69.hex_16.Thm_Pankov2026_fano_P_prime
-- name    : Pankov2026.fano_P_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:38:04.182189+00:00
-- url     : https://prove2.me/theorems/6916ea99-263e-5950-9882-c71973c2a268
-- title:
--   Example 9, Fig. 1(b): the Fano plane P'
-- statement:
--   Three points form a line of P' (distinct and in no support of a non-zero vector of S_3') iff they are one of 124, 137, 156, 236, 257, 345, 467.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Example 9 and Fig. 1(b)

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem fano_P_prime (B : Finset (Finset (Fin 7)))
    (hB : ∀ b, b ∈ B ↔ ∃ x ∈ rowSpan rowsS3', x ≠ 0 ∧ supp x = b) (i j t : Fin 7) :
    IsDualLineTriple B i j t ↔
      ({i, j, t} : Finset (Fin 7)) ∈ ({{0, 1, 3}, {0, 2, 6}, {0, 4, 5}, {1, 2, 5}, {1, 4, 6},
        {2, 3, 4}, {3, 5, 6}} : Finset (Finset (Fin 7))) := by
  sorry

end Pankov2026
