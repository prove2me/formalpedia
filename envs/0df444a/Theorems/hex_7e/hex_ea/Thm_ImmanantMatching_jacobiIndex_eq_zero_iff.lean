-- Prove2me | Theorems.hex_7e.hex_ea.Thm_ImmanantMatching_jacobiIndex_eq_zero_iff
-- name    : ImmanantMatching.jacobiIndex_eq_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:49:38.318565+00:00
-- url     : https://prove2.me/theorems/7eea5470-1807-5b57-a184-6d58317d88d4
-- title:
--   Jacobi Index eq zero iff: Exact characterization of r(s) = 0 iff s ≤ 3
-- statement:
--   Exact characterization of r(s) = 0 iff s ≤ 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.jacobiIndex_eq_zero_iff` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L136-L152

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.jacobiIndex_eq_zero_iff (s : Nat) : jacobiIndex s = 0 ↔ s ≤ 3 := by sorry
