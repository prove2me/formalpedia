-- Prove2me | Theorems.hex_91.hex_d6.Thm_ImmanantMatching_prefactor_gt_one_large_cores
-- name    : ImmanantMatching.prefactor_gt_one_large_cores
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:38.921859+00:00
-- url     : https://prove2.me/theorems/91d64027-cc3b-5d9d-9bf5-4333aba67398
-- title:
--   Prefactor gt one large cores: Strict prefactor excess (c+2)(c+1) > 2(2s+1)(⌊c/2⌋+1) for all s ≥ 4
-- statement:
--   Strict prefactor excess (c+2)(c+1) > 2(2s+1)(⌊c/2⌋+1) for all s ≥ 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.prefactor_gt_one_large_cores` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L280-L295

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.prefactor_gt_one_large_cores (s : Nat) (hs : s ≥ 4) :
    (coreSize s + 2) * (coreSize s + 1) > 2 * (2 * s + 1) * (coreSize s / 2 + 1) := by sorry
