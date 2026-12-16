-- Prove2me | Theorems.hex_8f.hex_2a.Thm_Pankov2026_k4_dual_lines_through_B0
-- name    : Pankov2026.k4_dual_lines_through_B0
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:55:14.687868+00:00
-- url     : https://prove2.me/theorems/8f2a3bd5-33a3-566e-8334-ac94c3a7a411
-- title:
--   Section 4, k = 4: every line of D* passes through B_0
-- statement:
--   If dual blocks B_p, B_p', B_p'' form a line (B_p'' = B_p symmetric difference B_p'), one of p, p', p'' is 0.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Section 4, paragraph after the Remark on self-duality

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem k4_dual_lines_through_B0 (B : Finset (Finset (Fin 15))) (hB : IsPaperDesignK4 B)
    (p p' p'' : Fin 15) (h : IsLine (dualBlock B p) (dualBlock B p') (dualBlock B p'')) :
    p = 0 ∨ p' = 0 ∨ p'' = 0 := by
  sorry

end Pankov2026
