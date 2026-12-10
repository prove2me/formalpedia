-- Prove2me | Theorems.hex_5b.hex_a6.Thm_Immanant3CycleRG_newton_e1_e2_zero_contradicts_nonzero_e3
-- name    : Immanant3CycleRG.newton_e1_e2_zero_contradicts_nonzero_e3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:56:18.463257+00:00
-- url     : https://prove2.me/theorems/5ba6bb95-9f74-5384-b3ae-2e859259f14a
-- title:
--   Newton e1 e2 zero contradicts nonzero e3: Theorem 18 (EXACT POWER-SUM CONTRADICTION FOR e_1 = e_2 = 0, e_3 = -C_2(delta_r) < 0)
-- statement:
--   Theorem 18 (EXACT POWER-SUM CONTRADICTION FOR e_1 = e_2 = 0, e_3 = -C_2(delta_r) < 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.newton_e1_e2_zero_contradicts_nonzero_e3` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L320-L328

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.newton_e1_e2_zero_contradicts_nonzero_e3 (r : Nat) (hr : 2 ≤ r) :
    let c : Int := (tri r : Int)
    (0 : Int) * 0 - 2 * 0 = 0 ∧ -(c * (c - 1)) ≠ 0 ∧ -(c * (c - 1)) ≤ -6 := by sorry
