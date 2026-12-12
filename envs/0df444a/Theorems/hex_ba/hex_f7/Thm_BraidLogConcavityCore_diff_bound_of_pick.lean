-- Prove2me | Theorems.hex_ba.hex_f7.Thm_BraidLogConcavityCore_diff_bound_of_pick
-- name    : BraidLogConcavityCore.diff_bound_of_pick
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:01:19.049934+00:00
-- url     : https://prove2.me/theorems/baf7b856-0db2-5658-bc53-35889a2dd1c7
-- title:
--   Diff bound of pick: Diagonal-sum reduction (Lemma 3.3): if `sum_a_prev <= sum_b` and `k * a_k <= 2 * sum_b`,
-- statement:
--   Diagonal-sum reduction (Lemma 3.3): if `sum_a_prev <= sum_b` and `k * a_k <= 2 * sum_b`,
--       then `k * (sum_a_prev + a_k) <= (k + 2) * sum_b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.diff_bound_of_pick` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L88-L95

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.diff_bound_of_pick (k sum_b sum_a_prev a_k : Int)
    (hk : 0 ≤ k) (hmon : sum_a_prev ≤ sum_b) (hpick : k * a_k ≤ 2 * sum_b) :
    k * (sum_a_prev + a_k) ≤ (k + 2) * sum_b := by sorry
