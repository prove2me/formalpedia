-- Prove2me | Theorems.hex_87.hex_3f.Thm_ImmanantMatching_twoCol_odd_mobius_disc_neg
-- name    : ImmanantMatching.twoCol_odd_mobius_disc_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:41.665561+00:00
-- url     : https://prove2.me/theorems/873f85f0-4a59-5188-9c44-0d4c36dcb09f
-- title:
--   Two Col odd mobius disc neg (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.twoCol_odd_mobius_disc_neg` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L465-L473

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.twoCol_odd_mobius_disc_neg (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 1)) ^ 2 - 4 * ((m + 2) * (m - 1)) * (m * (m - 1)) = -8 * m * (m - 1) ^ 2 ∧
    -8 * m * (m - 1) ^ 2 < 0 := by sorry
