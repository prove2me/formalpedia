-- Prove2me | Theorems.hex_64.hex_b9.Thm_Pankov2026_k4_dual_unique_central
-- name    : Pankov2026.k4_dual_unique_central
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:54:51.289387+00:00
-- url     : https://prove2.me/theorems/64b93b1e-7588-587d-8ebc-fc41eb2b752c
-- title:
--   Section 4, k = 4: B_0 is the unique central block of D*
-- statement:
--   If the dual block B_p is a central block of D* then p = 0.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Section 4, paragraph after the Remark on self-duality

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem k4_dual_unique_central (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B)
    (p : Fin 15) (hp : IsCentralBlock (Finset.univ.image (dualBlock B)) (dualBlock B p)) :
    p = 0 := by
  sorry

end Pankov2026
