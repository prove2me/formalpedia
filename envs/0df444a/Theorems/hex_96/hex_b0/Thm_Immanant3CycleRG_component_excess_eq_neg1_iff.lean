-- Prove2me | Theorems.hex_96.hex_b0.Thm_Immanant3CycleRG_component_excess_eq_neg1_iff
-- name    : Immanant3CycleRG.component_excess_eq_neg1_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:54:06.094366+00:00
-- url     : https://prove2.me/theorems/96b0f179-5fe8-5a54-9d8b-765f972c46eb
-- title:
--   Component excess eq neg1 iff: Theorem 11 (ISOLATED 2-CYCLE CHARACTERIZATION): 3*e - 2*V = -1 <-> V = 2 ∧ e = 1
-- statement:
--   Theorem 11 (ISOLATED 2-CYCLE CHARACTERIZATION): 3*e - 2*V = -1 <-> V = 2 ∧ e = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.component_excess_eq_neg1_iff` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L222-L227

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.component_excess_eq_neg1_iff (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    (3 * e - 2 * V = -1) ↔ (V = 2 ∧ e = 1) := by sorry
