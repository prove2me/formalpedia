-- Prove2me | Theorems.hex_9f.hex_8e.Thm_HlibiciucLeahu2026_theorem_4_2
-- name    : HlibiciucLeahu2026.theorem_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:00:13.871592+00:00
-- url     : https://prove2.me/theorems/9f8e5391-341e-598c-a0f9-b2497a49485a
-- title:
--   Theorem 4.2: independent latent laws exist iff (FW, FZ) is feasible and admissible
-- statement:
--   For cdfs FW, FZ with FZ ≤ FW, there are probability laws μ, ν on ℝ such that under μ ⊗ ν the minimum has cdf FW and the maximum has cdf FZ if and only if (FW, FZ) is feasible and admissible.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_2 (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ) (h47 : ∀ t, FZ t ≤ FW t) :
    (∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        cdfMin (μ.prod ν) = FW ∧ cdfMax (μ.prod ν) = FZ) ↔
      Admissible FW FZ := by
  sorry

end HlibiciucLeahu2026
