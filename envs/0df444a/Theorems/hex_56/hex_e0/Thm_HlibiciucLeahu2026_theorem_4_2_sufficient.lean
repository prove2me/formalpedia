-- Prove2me | Theorems.hex_56.hex_e0.Thm_HlibiciucLeahu2026_theorem_4_2_sufficient
-- name    : HlibiciucLeahu2026.theorem_4_2_sufficient
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:54.717487+00:00
-- url     : https://prove2.me/theorems/56e08676-962f-5519-a968-87060fba93ae
-- title:
--   Theorem 4.2 (ii) ⇒ (i) at the cdf level
-- statement:
--   For an admissible pair of cdfs with FZ ≤ FW, u+ and u- are cdfs and satisfy (4.1).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_2_sufficient (FW FZ : ℝ → ℝ) (hW : IsCDF FW) (hZ : IsCDF FZ)
    (h47 : ∀ t, FZ t ≤ FW t) (hadm : Admissible FW FZ) :
    IsCDF (uPlus FW FZ) ∧ IsCDF (uMinus FW FZ) ∧
      IndepExtrema (uPlus FW FZ) (uMinus FW FZ) FW FZ := by
  sorry

end HlibiciucLeahu2026
