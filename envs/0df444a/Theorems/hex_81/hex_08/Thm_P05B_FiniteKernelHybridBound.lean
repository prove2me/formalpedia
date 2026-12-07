-- Prove2me | Theorems.hex_81.hex_08.Thm_P05B_FiniteKernelHybridBound
-- name    : P05B_FiniteKernelHybridBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:10:23.642783+00:00
-- url     : https://prove2.me/theorems/8108938d-24ec-516d-8c6e-7280a68e6aad
-- title:
--   Total variation is bounded by initial distance plus cumulative kernel gaps
-- statement:
--   For two finite-state time-inhomogeneous stochastic-kernel evolutions, the total-variation distance after n steps is at most the initial distance plus the sum of the pointwise kernel distances, each averaged against the first evolution's current state distribution. The first initial weight is required to be nonnegative; both kernels are stochastic. This is a generic finite-state hybrid subtheorem, not the complete finite-memory result for arbitrary history-summary models.
-- source:
--   Finite-state hybrid component of the P05-B approximate finite-memory analysis.

import Definitions.hex_c4.hex_8b.Def_P05B_FiniteKernelEvolution

theorem P05B_FiniteKernelHybridBound {α : Type} [Fintype α] (μ ν : α → ℝ) (K L : ℕ → α → α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hK : ∀ n, P05B.IsKernel (K n)) (hL : ∀ n, P05B.IsKernel (L n)) (n : ℕ) : P05B.tv (P05BHybrid.evolve μ K n) (P05BHybrid.evolve ν L n) ≤ P05B.tv μ ν + ∑ i ∈ Finset.range n, P05B.weightedKernelTV (P05BHybrid.evolve μ K i) (K i) (L i) := by sorry
