-- Prove2me | Theorems.hex_96.hex_bf.Thm_HlibiciucLeahu2026_example_5_3
-- name    : HlibiciucLeahu2026.example_5_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:06:48.816894+00:00
-- url     : https://prove2.me/theorems/96bf7307-b4ce-58c4-bbd3-ee21f339a9ea
-- title:
--   Section 5.3 example: the exact tail 1/70
-- statement:
--   For four (0,0) and four (1,1) pairs, the inclusive hypergeometric upper tail is 1/70 at k = 4 and 0 otherwise, and 1/70 < 0.025.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Section 5.3

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem example_5_3 :
    (∀ k ∈ Finset.range 9,
      (∑ z ∈ Finset.Icc 4 (8 - k), (Nat.choose k z * Nat.choose (8 - k) (8 - k - z) : ℚ)) /
          Nat.choose 8 (8 - k) = if k = 4 then 1 / 70 else 0) ∧
    (1 / 70 : ℚ) < 5 / 100 / 2 := by
  sorry

end HlibiciucLeahu2026
