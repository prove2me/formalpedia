-- Prove2me | Theorems.hex_7c.hex_e8.Thm_ImmanantMatching_stSize_eq
-- name    : ImmanantMatching.stSize_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:14.407179+00:00
-- url     : https://prove2.me/theorems/7ce83df1-0306-5ee6-b24e-59d42c36a0c5
-- title:
--   St Size eq (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.stSize_eq` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L55-L58

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.stSize_eq (s w : Nat) : 2 * stSize s w = s * (s + 1) + 4 * w := by sorry
