-- Prove2me | Theorems.hex_82.hex_37.Thm_ImmanantMatching_col1TopProd_telescope
-- name    : ImmanantMatching.col1TopProd_telescope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:49:55.332424+00:00
-- url     : https://prove2.me/theorems/8237f5a7-d45e-562d-8629-8e80850c73f4
-- title:
--   Col1 Top Prod telescope: Inductive telescoping of the top-staircase column-1 hook product under w ↦ w + 1:
-- statement:
--   Inductive telescoping of the top-staircase column-1 hook product under w ↦ w + 1:
--       col1TopProd s (w + 1) * (2w + 1) = col1TopProd s w * (2w + 2s + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.col1TopProd_telescope` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L202-L215

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.col1TopProd_telescope (s w : Nat) :
    col1TopProd s (w + 1) * (2 * w + 1) = col1TopProd s w * (2 * w + 2 * s + 1) := by sorry
