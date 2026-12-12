-- Prove2me | Theorems.hex_a9.hex_98.Thm_ImmanantMatching_kraw3_binomial_identity
-- name    : ImmanantMatching.kraw3_binomial_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:44.857804+00:00
-- url     : https://prove2.me/theorems/a998de24-9755-52c4-87f8-1201a4f8d850
-- title:
--   Kraw3 binomial identity (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw3_binomial_identity` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L404-L410

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw3_binomial_identity (N k : Int) :
    (N - k) * (N - k - 1) * (N - k - 2)
    - 3 * k * (N - k) * (N - k - 1)
    + 3 * k * (k - 1) * (N - k)
    - k * (k - 1) * (k - 2) = kraw3Scaled N k := by sorry
