-- Prove2me | Theorems.hex_94.hex_12.Thm_Immanant3CycleRG_two_mul_tri
-- name    : Immanant3CycleRG.two_mul_tri
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:53:07.343727+00:00
-- url     : https://prove2.me/theorems/9412d695-d321-598b-b597-c1cac24b5fb5
-- title:
--   Two mul tri: Theorem 1 (EXACT DOUBLE TRIANGULAR IDENTITY): 2 * tri(r) = r * (r + 1)
-- statement:
--   Theorem 1 (EXACT DOUBLE TRIANGULAR IDENTITY): 2 * tri(r) = r * (r + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.two_mul_tri` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L24-L35

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.two_mul_tri (r : Nat) : 2 * tri r = r * (r + 1) := by sorry
