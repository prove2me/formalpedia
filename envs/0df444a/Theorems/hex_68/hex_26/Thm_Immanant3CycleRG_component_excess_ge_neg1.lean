-- Prove2me | Theorems.hex_68.hex_26.Thm_Immanant3CycleRG_component_excess_ge_neg1
-- name    : Immanant3CycleRG.component_excess_ge_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:53:56.384913+00:00
-- url     : https://prove2.me/theorems/68265186-29f9-5a40-b484-8384f4c87575
-- title:
--   Component excess ge neg1: Theorem 10 (CONNECTED COMPONENT EXCESS LOWER BOUND): 3*e - 2*V >= -1
-- statement:
--   Theorem 10 (CONNECTED COMPONENT EXCESS LOWER BOUND): 3*e - 2*V >= -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.component_excess_ge_neg1` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L217-L220

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.component_excess_ge_neg1 (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    -1 ≤ 3 * e - 2 * V := by sorry
