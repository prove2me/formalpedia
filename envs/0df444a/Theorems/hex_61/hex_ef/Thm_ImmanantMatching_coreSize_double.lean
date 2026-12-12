-- Prove2me | Theorems.hex_61.hex_ef.Thm_ImmanantMatching_coreSize_double
-- name    : ImmanantMatching.coreSize_double
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:49:23.70338+00:00
-- url     : https://prove2.me/theorems/61ef4a4b-39ed-587c-9d15-0c3607fd9c66
-- title:
--   Core Size double (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.coreSize_double` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L45-L53

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.coreSize_double (s : Nat) : 2 * coreSize s = s * (s + 1) := by sorry
