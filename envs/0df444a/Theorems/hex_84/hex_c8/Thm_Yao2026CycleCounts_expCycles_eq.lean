-- Prove2me | Theorems.hex_84.hex_c8.Thm_Yao2026CycleCounts_expCycles_eq
-- name    : Yao2026CycleCounts.expCycles_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:55.58537+00:00
-- url     : https://prove2.me/theorems/84c8a9db-6046-5839-a663-308f4e910b04
-- title:
--   First moment formula: E[C_k] = sum over k-cycles of prod p_e
-- statement:
--   The expected number of k-cycles equals the sum, over k-cycles C made of possible edges, of the product of p_e over e in C.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, proof of Theorem 2.4

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

open Classical in
theorem expCycles_eq (N : ℕ) [NeZero N] (c α : ℝ) (k : ℕ) :
    expCycles N c α k = ∑ C ∈ (offDiag N).powerset with IsCycleEdges k C,
      ∏ e ∈ C, pEdge c α e := by
  sorry

end Yao2026CycleCounts
