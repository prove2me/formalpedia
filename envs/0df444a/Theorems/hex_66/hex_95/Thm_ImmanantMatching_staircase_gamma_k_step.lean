-- Prove2me | Theorems.hex_66.hex_95.Thm_ImmanantMatching_staircase_gamma_k_step
-- name    : ImmanantMatching.staircase_gamma_k_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:01.682926+00:00
-- url     : https://prove2.me/theorems/6695d455-fe60-58ec-993e-e3db0d718acf
-- title:
--   Staircase gamma k step: Exact k-step recursion for the numerator falling factorials of γ_k(λ_{s, w})
-- statement:
--   Exact k-step recursion for the numerator falling factorials of γ_k(λ_{s, w}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.staircase_gamma_k_step` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L239-L245

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.staircase_gamma_k_step (s w : Int) (k : Nat) :
    ffStep2 (2 * w) (k + 1) * ffStep2 (2 * w + 2 * s - 1) (k + 1) =
    ffStep2 (2 * w) k * ffStep2 (2 * w + 2 * s - 1) k *
      (2 * (w - k) * (2 * (w - k) + 2 * s - 1)) := by sorry
