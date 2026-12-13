-- Prove2me | Theorems.hex_a8.hex_49.Thm_HlibiciucLeahu2026_theorem_4_1_cdfs
-- name    : HlibiciucLeahu2026.theorem_4_1_cdfs
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:30.138502+00:00
-- url     : https://prove2.me/theorems/a849556e-0dfd-5037-8e0d-f610fe0fab59
-- title:
--   Theorem 4.1 (ii) ⇒ (i), cdf part
-- statement:
--   If A² = M² - FZ and the symmetrized square masses are nonnegative, then M + A and M - A are cdfs.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.1

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_1_cdfs (FW FZ A : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (hA : ∀ t, A t ^ 2 = midM FW FZ t ^ 2 - FZ t)
    (hsq : ∀ s t, s < t → 0 ≤ (midM FW FZ t - midM FW FZ s) ^ 2 - (A t - A s) ^ 2) :
    IsCDF (fun t => midM FW FZ t + A t) ∧ IsCDF (fun t => midM FW FZ t - A t) := by
  sorry

end HlibiciucLeahu2026
