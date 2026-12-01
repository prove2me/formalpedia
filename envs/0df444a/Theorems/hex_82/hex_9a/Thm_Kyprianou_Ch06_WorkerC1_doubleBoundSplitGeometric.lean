-- Prove2me | Theorems.hex_82.hex_9a.Thm_Kyprianou_Ch06_WorkerC1_doubleBoundSplitGeometric
-- name    : Kyprianou.Ch06.WorkerC1.doubleBoundSplitGeometric
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:59:06.406288+00:00
-- url     : https://prove2.me/theorems/829aab0d-6d64-519f-a960-4f3b4b972af2
-- title:
--   Split double geometric bound for cross-mesh pairs
-- statement:
--   Split double sum over i,k<N of beta^i alpha^{k-i} (upper triangle) and beta^k alpha^{i-k} (lower triangle) is bounded by (1+alpha)/((1-alpha)(1-beta)). This is the analytic core of the cross-mesh estimate hC_ge for 93e42cef.
-- source:
--   Generalisation of /tmp/test_double2.lean double_bound_test proved in split93e/01_double_bound.lean; needed for K+J-cb*K-ca*J<=C cross term in 93e42cef.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic

theorem Kyprianou.Ch06.WorkerC1.doubleBoundSplitGeometric (α β : Real) (hβ_nonneg : 0 ≤ β) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1) (hβ_lt_one : β < 1) : ∀ N, ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, (if i ≤ k then (β ^ i) * (α ^ (k - i)) else (β ^ k) * (α ^ (i - k))) ≤ (1 + α) / ((1 - α) * (1 - β)) := by sorry
