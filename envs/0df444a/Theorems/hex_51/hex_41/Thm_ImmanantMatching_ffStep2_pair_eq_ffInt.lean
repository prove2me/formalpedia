-- Prove2me | Theorems.hex_51.hex_41.Thm_ImmanantMatching_ffStep2_pair_eq_ffInt
-- name    : ImmanantMatching.ffStep2_pair_eq_ffInt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:08.173546+00:00
-- url     : https://prove2.me/theorems/5141b7ba-e152-53cd-8404-9ae9ebfa574b
-- title:
--   Ff Step2 pair eq ff Int: Exact pairing of denominator falling factorials:
-- statement:
--   Exact pairing of denominator falling factorials:
--       ffStep2 n k * ffStep2 (n - 1) k = ffInt n (2 * k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.ffStep2_pair_eq_ffInt` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L247-L258

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.ffStep2_pair_eq_ffInt (n : Int) : ∀ k : Nat,
    ffStep2 n k * ffStep2 (n - 1) k = ffInt n (2 * k) := by sorry
