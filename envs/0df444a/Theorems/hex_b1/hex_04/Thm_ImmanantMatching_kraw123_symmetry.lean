-- Prove2me | Theorems.hex_b1.hex_04.Thm_ImmanantMatching_kraw123_symmetry
-- name    : ImmanantMatching.kraw123_symmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:51:14.609816+00:00
-- url     : https://prove2.me/theorems/b104b7fb-103e-571d-b203-591baf394fae
-- title:
--   Kraw123 symmetry (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw123_symmetry` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L425-L430

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw123_symmetry (N k : Int) :
    kraw1 N (N - k) = -kraw1 N k ∧
    kraw2Scaled N (N - k) = kraw2Scaled N k ∧
    kraw3Scaled N (N - k) = -kraw3Scaled N k := by sorry
