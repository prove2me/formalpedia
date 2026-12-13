-- Prove2me | Theorems.hex_a9.hex_67.Thm_HlibiciucLeahu2026_prop_5_2_global
-- name    : HlibiciucLeahu2026.prop_5_2_global
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:05:59.944095+00:00
-- url     : https://prove2.me/theorems/a9672d6d-449b-5494-a403-f903063d080d
-- title:
--   Proposition 5.2: global magnitude bound
-- statement:
--   |sqrt(max(D̂, 0))/2 - sqrt(D)/2| ≤ sqrt ε when |D̂ - D| ≤ 4ε.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Proposition 5.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem prop_5_2_global (D Dh ε : ℝ) (hD : 0 ≤ D) (h : |Dh - D| ≤ 4 * ε) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤ Real.sqrt ε := by
  sorry

end HlibiciucLeahu2026
