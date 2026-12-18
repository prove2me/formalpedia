-- Prove2me | Theorems.hex_93.hex_04.Thm_SimpleDynMech_sparse_allocation_optimum
-- name    : SimpleDynMech.sparse_allocation_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:25:11.842592+00:00
-- url     : https://prove2.me/theorems/9304633a-8c86-59e2-bfaa-d08e0f337487
-- title:
--   An optimal profile of sparse monotone allocations
-- statement:
--   With no capacity constraint an optimal monotone allocation profile can use a single cutoff in every period. With an inventory bound it can use a mixture of two cutoffs per period. Formally, with $k$ copies of the inventory bound there exists an optimal profile made of mixtures of $k+1$ cutoff rules. Optimality compares its allocation revenue with every monotone profile satisfying the same bounds.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorems 1 and 2, pp. 16–17, optimal one-step and two-step allocations.

import Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
open SimpleDynMech Set

theorem SimpleDynMech.sparse_allocation_optimum (m : Market) (k : ℕ) :
    ∃ r : ℕ → ℝ → ℝ, (∀ t < m.T, CutMixture (k+1) (r t)) ∧
      (∀ _ : Fin k, allocationSold m r ≤ m.I) ∧
      ∀ R : ℕ → ℝ → ℝ,
        (∀ t < m.T, MonotoneOn (R t) (Icc (0:ℝ) 1) ∧ MapsTo (R t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) →
        (∀ _ : Fin k, allocationSold m R ≤ m.I) → allocationRevenue m R ≤ allocationRevenue m r := by sorry
