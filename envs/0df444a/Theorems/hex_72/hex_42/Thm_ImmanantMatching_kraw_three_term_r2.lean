-- Prove2me | Theorems.hex_72.hex_42.Thm_ImmanantMatching_kraw_three_term_r2
-- name    : ImmanantMatching.kraw_three_term_r2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:20.191655+00:00
-- url     : https://prove2.me/theorems/72428d11-1985-5c1f-8f28-ecc7653a4595
-- title:
--   Kraw three term r2 (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw_three_term_r2` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L432-L435

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw_three_term_r2 (N k : Int) :
    kraw3Scaled N k = (N - 2 * k) * kraw2Scaled N k - 2 * (N - 1) * kraw1 N k := by sorry
