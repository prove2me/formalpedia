-- Prove2me | Theorems.hex_50.hex_42.Thm_HlibiciucLeahu2026_prop_5_1_R
-- name    : HlibiciucLeahu2026.prop_5_1_R
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:05:34.001201+00:00
-- url     : https://prove2.me/theorems/5042a665-d3c3-5589-9ec0-4106c8dcae7e
-- title:
--   Proposition 5.1, (5.5): plug-in error for R
-- statement:
--   Uniform errors ε in M and Hs give |R̂ - R| ≤ 3ε pointwise.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Proposition 5.1

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem prop_5_1_R (a b c d h h' ε : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) (hh : |h' - h| ≤ ε) :
    |a * b - c * d| ≤ 2 * ε ∧ |(a * b - h') - (c * d - h)| ≤ 3 * ε := by
  sorry

end HlibiciucLeahu2026
