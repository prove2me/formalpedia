-- Prove2me | Theorems.hex_93.hex_0b.Thm_Pankov2026_prop1_k4
-- name    : Pankov2026.prop1_k4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:39:49.048501+00:00
-- url     : https://prove2.me/theorems/930ba60c-66b7-549c-a297-190001423e68
-- title:
--   Proposition 1 for k = 4 from Example 9
-- statement:
--   S_4 = <bar S_3, s_0> and S_4' = <bar S_3', s_0'> are 4-dimensional binary simplex codes in F_2^15 with zero intersection.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Proof of Proposition 1

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem prop1_k4 :
    IsSimplexCode 4 (rowSpan rowsS4) ∧ IsSimplexCode 4 (rowSpan rowsS4') ∧
    rowSpan rowsS4 ⊓ rowSpan rowsS4' = ⊥ := by
  sorry

end Pankov2026
