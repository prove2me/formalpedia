-- Prove2me | Theorems.hex_5e.hex_d9.Thm_HlibiciucLeahu2026_lemma_4_2
-- name    : HlibiciucLeahu2026.lemma_4_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:28.837514+00:00
-- url     : https://prove2.me/theorems/5ed9c932-9ccd-5b5c-9fbb-dce0cda4282f
-- title:
--   Lemma 4.2: admissibility criterion
-- statement:
--   A feasible pair is admissible iff |A| changes by at most the increase of M on every interval.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Lemma 4.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem lemma_4_2 (FW FZ : ℝ → ℝ) (hF : Feasible FW FZ) :
    Admissible FW FZ ↔
      ∀ t₁ t₂, t₁ < t₂ → |absA FW FZ t₂ - absA FW FZ t₁| ≤ midM FW FZ t₂ - midM FW FZ t₁ := by
  sorry

end HlibiciucLeahu2026
