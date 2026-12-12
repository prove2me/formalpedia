-- Prove2me | Theorems.hex_4f.hex_1f.Thm_ImmanantMatching_kraw1_even_sign_flip
-- name    : ImmanantMatching.kraw1_even_sign_flip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:01.880222+00:00
-- url     : https://prove2.me/theorems/4f1f5eda-0263-5643-9064-1bdf9915efa8
-- title:
--   Kraw1 even sign flip (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw1_even_sign_flip` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L415-L420

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw1_even_sign_flip (m : Int) :
    kraw1 (2 * m - 1) m = -1 ∧ (∀ k : Int, k ≤ m - 1 → kraw1 (2 * m - 1) k ≥ 1) := by sorry
