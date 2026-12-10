-- Prove2me | Theorems.hex_77.hex_2b.Thm_Immanant3CycleRG_staircase_C2_eq_four_c_cm1
-- name    : Immanant3CycleRG.staircase_C2_eq_four_c_cm1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:55:54.335043+00:00
-- url     : https://prove2.me/theorems/772b0452-1419-5812-87af-1c861db82714
-- title:
--   Staircase C2 eq four c cm1: Theorem 4 (EXACT STAIRCASE SECOND CONTENT MOMENT IDENTITY):
-- statement:
--   Theorem 4 (EXACT STAIRCASE SECOND CONTENT MOMENT IDENTITY):
--       r * (r - 1) * (r + 1) * (r + 2) = 4 * c(r) * (c(r) - 1) for every r : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.staircase_C2_eq_four_c_cm1` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L52-L84

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.staircase_C2_eq_four_c_cm1 (r : Nat) :
    (r : Int) * ((r : Int) - 1) * ((r : Int) + 1) * ((r : Int) + 2) =
    4 * (tri r : Int) * ((tri r : Int) - 1) := by sorry
