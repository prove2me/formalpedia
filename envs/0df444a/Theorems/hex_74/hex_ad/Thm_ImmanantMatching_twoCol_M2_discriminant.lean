-- Prove2me | Theorems.hex_74.hex_ad.Thm_ImmanantMatching_twoCol_M2_discriminant
-- name    : ImmanantMatching.twoCol_M2_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:26.759007+00:00
-- url     : https://prove2.me/theorems/74ad775f-f296-5b43-925a-22345bd55e8c
-- title:
--   Two Col M2 discriminant (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.twoCol_M2_discriminant` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L446-L448

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.twoCol_M2_discriminant (n : Int) :
    (n - 4) ^ 2 * (n - 3) - n * ((n - 6) ^ 2 + (n - 4)) = 8 * (n - 6) := by sorry
