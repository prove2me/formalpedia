-- Prove2me | Theorems.hex_91.hex_2b.Thm_Yao2026CycleCounts_thm24_sub
-- name    : Yao2026CycleCounts.thm24_sub
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T15:15:26.786241+00:00
-- url     : https://prove2.me/theorems/912b547a-bc29-5e0e-a3e3-89491b97798f
-- title:
--   Theorem 2.4(i): E[C_k] tends to gamma_k when alpha < alpha_k
-- statement:
--   For k >= 3, c > 0 and 0 < alpha < 1 - 1/k, the series sum_{m>=1} a(m)^k converges and the expected number of k-cycles tends to gamma_k = (c^k/(2k))(a(0)^k + 2 sum_{m>=1} a(m)^k) as N tends to infinity.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Theorem 2.4(i)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem thm24_sub {c α : ℝ} {k : ℕ} (hk : 3 ≤ k) (hc : 0 < c) (hα0 : 0 < α)
    (hαk : α < alphaK k) :
    Summable (fun m : ℕ => aInt α (m + 1) ^ k) ∧
      Tendsto (fun n : ℕ => expCycles (n + 1) c α k) atTop (𝓝 (gammaK c α k)) := by
  sorry

end Yao2026CycleCounts
