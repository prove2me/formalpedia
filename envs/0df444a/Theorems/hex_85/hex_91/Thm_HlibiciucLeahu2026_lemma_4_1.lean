-- Prove2me | Theorems.hex_85.hex_91.Thm_HlibiciucLeahu2026_lemma_4_1
-- name    : HlibiciucLeahu2026.lemma_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:16.531498+00:00
-- url     : https://prove2.me/theorems/8591038d-d56a-50d9-912c-c3ac74df79d3
-- title:
--   Lemma 4.1: feasibility criterion
-- statement:
--   For 0 ≤ FZ ≤ FW ≤ 1, feasibility is equivalent to sqrt FZ + sqrt(1 - FW) ≤ 1 and to 2 sqrt FZ - FZ ≤ FW.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Lemma 4.1

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem lemma_4_1 (FW FZ : ℝ → ℝ) (h47 : ∀ t, 0 ≤ FZ t ∧ FZ t ≤ FW t ∧ FW t ≤ 1) :
    (Feasible FW FZ ↔ ∀ t, Real.sqrt (FZ t) + Real.sqrt (1 - FW t) ≤ 1) ∧
    (Feasible FW FZ ↔ ∀ t, 2 * Real.sqrt (FZ t) - FZ t ≤ FW t) ∧
    (Feasible FW FZ → ∀ t, uPlus FW FZ t ∈ Set.Icc (0 : ℝ) 1 ∧ uMinus FW FZ t ∈ Set.Icc (0 : ℝ) 1) := by
  sorry

end HlibiciucLeahu2026
