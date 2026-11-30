-- Prove2me | Theorems.hex_bc.hex_a2.Thm_SortingCounterexamples_Optimal_UB_cell_volume
-- name    : SortingCounterexamples.Optimal.UB.cell_volume
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:27.373725+00:00
-- url     : https://prove2.me/theorems/bca23aab-c3d9-43bc-852e-7c9b88581f1c
-- title:
--   Every ranking cell has volume $1/n!$
-- statement:
--   For every ranking $\sigma$ of the items $\{0,\dots,n-1\}$, the open cell
--   $$C_\sigma=\{x\in(0,1)^n:\ x_{\sigma(0)}<x_{\sigma(1)}<\dots<x_{\sigma(n-1)}\}$$
--   has Lebesgue measure
--   $$\operatorname{vol}(C_\sigma)=\frac1{n!}.$$
--
--   Up to null boundaries the $n!$ cells partition the cube, and by symmetry they all have the same volume; this is used in the source to normalize the uniform law on the target cell.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Section 4.1 (the cells $C_\pi$, "by symmetry they all have volume 1/n!")

import Mathlib
import Definitions.hex_7d.hex_9c.Def_SortingCounterexamples_Optimal_WeightedUpdate

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- Every open ranking cell `C_σ ⊆ (0,1)ⁿ` has Lebesgue volume `1/n!`. -/
theorem UB.cell_volume {n : ℕ} (σ : Ranking n) :
    volume (cell σ) = ((Nat.factorial n : ℝ≥0∞))⁻¹ := by sorry

end SortingCounterexamples.Optimal
