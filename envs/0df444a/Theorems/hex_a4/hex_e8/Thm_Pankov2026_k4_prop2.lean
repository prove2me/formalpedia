-- Prove2me | Theorems.hex_a4.hex_e8.Thm_Pankov2026_k4_prop2
-- name    : Pankov2026.k4_prop2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:45:50.60876+00:00
-- url     : https://prove2.me/theorems/a4e85b1b-0362-53b4-be2b-f4a9ac70746b
-- title:
--   Section 4, k = 4: B_0 = S \ Y and Proposition 2
-- statement:
--   A block of D contains the point 0 iff its vector lies in S \ Y, and the dual block B_0 is a central block of the dual design D*.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Section 4, Proposition 2

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem k4_prop2 (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B) :
    (∀ b ∈ B, 0 ∈ b ↔ (indVec b ∈ rowSpan rowsS ∧ indVec b ∉ rowSpan rowsY4)) ∧
    IsCentralBlock (Finset.univ.image (dualBlock B)) (dualBlock B 0) := by
  sorry

end Pankov2026
