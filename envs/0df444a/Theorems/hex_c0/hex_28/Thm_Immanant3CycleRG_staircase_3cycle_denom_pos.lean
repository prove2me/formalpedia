-- Prove2me | Theorems.hex_c0.hex_28.Thm_Immanant3CycleRG_staircase_3cycle_denom_pos
-- name    : Immanant3CycleRG.staircase_3cycle_denom_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:56:12.307271+00:00
-- url     : https://prove2.me/theorems/c028b0de-411d-55e9-850b-dc3c35c7f02b
-- title:
--   Staircase 3cycle denom pos: Theorem 3 (EXACT STAIRCASE 3-CYCLE DENOMINATOR IDENTITY):
-- statement:
--   Theorem 3 (EXACT STAIRCASE 3-CYCLE DENOMINATOR IDENTITY):
--       2 * c(r) - 4 = r^2 + r - 4 and >= 2 for all r >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.staircase_3cycle_denom_pos` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L43-L50

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.staircase_3cycle_denom_pos (r : Nat) (hr : 2 ≤ r) :
    2 * tri r - 4 = r * r + r - 4 ∧ 2 ≤ 2 * tri r - 4 := by sorry
