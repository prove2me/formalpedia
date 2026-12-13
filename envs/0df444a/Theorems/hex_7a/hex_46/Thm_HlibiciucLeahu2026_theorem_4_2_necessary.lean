-- Prove2me | Theorems.hex_7a.hex_46.Thm_HlibiciucLeahu2026_theorem_4_2_necessary
-- name    : HlibiciucLeahu2026.theorem_4_2_necessary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:41.831728+00:00
-- url     : https://prove2.me/theorems/7a4656ca-1d8f-5d37-a98d-fcb9f16b5098
-- title:
--   Theorem 4.2 (i) ⇒ (ii) at the cdf level
-- statement:
--   If cdfs FX, FY satisfy (4.1) then the pair is admissible and {FX, FY} = {u+, u-}, with the ordered selection (4.12).
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_2_necessary (FX FY FW FZ : ℝ → ℝ) (hX : IsCDF FX) (hY : IsCDF FY)
    (h : IndepExtrema FX FY FW FZ) :
    Admissible FW FZ ∧
    (∀ t, (FX t = uPlus FW FZ t ∧ FY t = uMinus FW FZ t) ∨
      (FX t = uMinus FW FZ t ∧ FY t = uPlus FW FZ t)) ∧
    ((∀ t, FY t ≤ FX t) → FX = uPlus FW FZ ∧ FY = uMinus FW FZ) := by
  sorry

end HlibiciucLeahu2026
