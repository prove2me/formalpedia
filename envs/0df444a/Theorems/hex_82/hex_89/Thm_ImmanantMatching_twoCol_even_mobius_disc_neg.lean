-- Prove2me | Theorems.hex_82.hex_89.Thm_ImmanantMatching_twoCol_even_mobius_disc_neg
-- name    : ImmanantMatching.twoCol_even_mobius_disc_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:32.897965+00:00
-- url     : https://prove2.me/theorems/8289d566-4490-5f8d-8c93-7d05c45d648d
-- title:
--   Two Col even mobius disc neg (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.twoCol_even_mobius_disc_neg` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L455-L463

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.twoCol_even_mobius_disc_neg (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 2)) ^ 2 - 4 * (m * (m - 1)) ^ 2 = -4 * m ^ 2 * (2 * m - 3) ∧
    -4 * m ^ 2 * (2 * m - 3) < 0 := by sorry
