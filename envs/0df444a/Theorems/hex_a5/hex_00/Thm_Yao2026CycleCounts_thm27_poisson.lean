-- Prove2me | Theorems.hex_a5.hex_00.Thm_Yao2026CycleCounts_thm27_poisson
-- name    : Yao2026CycleCounts.thm27_poisson
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:27.815115+00:00
-- url     : https://prove2.me/theorems/a500246e-c332-52a7-86f9-dad23e0da97f
-- title:
--   Theorem 2.7: C_k converges to Poisson(gamma_k) for alpha < 2/3
-- statement:
--   For k >= 3, c > 0 and 0 < alpha < 2/3, P(C_k = j) tends to e^(-gamma_k) gamma_k^j / j! for every j.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Theorem 2.7

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem thm27_poisson {c α : ℝ} {k : ℕ} (hk : 3 ≤ k) (hc : 0 < c) (hα0 : 0 < α)
    (hα : α < 2 / 3) (j : ℕ) :
    Tendsto (fun n : ℕ => probCycles (n + 1) c α k j) atTop
      (𝓝 (poissonPMF (gammaK c α k) j)) := by
  sorry

end Yao2026CycleCounts
