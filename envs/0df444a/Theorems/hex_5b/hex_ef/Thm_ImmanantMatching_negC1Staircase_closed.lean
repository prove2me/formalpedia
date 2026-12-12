-- Prove2me | Theorems.hex_5b.hex_ef.Thm_ImmanantMatching_negC1Staircase_closed
-- name    : ImmanantMatching.negC1Staircase_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:13.681199+00:00
-- url     : https://prove2.me/theorems/5befa400-6bbb-56d3-9470-af23d747fdb1
-- title:
--   Neg C1 Staircase closed (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.negC1Staircase_closed` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L265-L271

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.negC1Staircase_closed (s : Nat) : ∀ w : Nat,
    negC1Staircase s w = (w : Int) * (2 * (w : Int) + 2 * (s : Int) - 1) := by sorry
