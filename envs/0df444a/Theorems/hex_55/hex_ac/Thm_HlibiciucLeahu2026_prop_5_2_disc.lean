-- Prove2me | Theorems.hex_55.hex_ac.Thm_HlibiciucLeahu2026_prop_5_2_disc
-- name    : HlibiciucLeahu2026.prop_5_2_disc
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:05:46.854176+00:00
-- url     : https://prove2.me/theorems/55ac6664-8650-5c70-8ef5-28f553ad3e64
-- title:
--   Proposition 5.2: the discriminant is 4-Lipschitz
-- statement:
--   On [0, 1]², |D(u, v) - D(u', v')| ≤ 4ε when both coordinates move by at most ε.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Proposition 5.2

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem prop_5_2_disc (u v u' v' ε : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (h1 : |u - u'| ≤ ε) (h2 : |v - v'| ≤ ε) :
    |disc u v - disc u' v'| ≤ 4 * ε := by
  sorry

end HlibiciucLeahu2026
