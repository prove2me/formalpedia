-- Prove2me | Theorems.hex_9f.hex_d0.Thm_Yao2026CycleCounts_sum_graphProb
-- name    : Yao2026CycleCounts.sum_graphProb
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:30.041421+00:00
-- url     : https://prove2.me/theorems/9fd0946b-831e-5011-9f11-eadea766d072
-- title:
--   The graph probabilities sum to 1
-- statement:
--   Summing the product law over all edge sets of possible edges gives 1.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 1, model (independent edges)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem sum_graphProb (N : ℕ) [NeZero N] (c α : ℝ) :
    ∑ E ∈ (offDiag N).powerset, graphProb N c α E = 1 := by
  sorry

end Yao2026CycleCounts
