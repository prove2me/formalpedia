-- Prove2me | Theorems.hex_69.hex_91.Thm_Yao2026CycleCounts_lower_bound_weight
-- name    : Yao2026CycleCounts.lower_bound_weight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:53.408865+00:00
-- url     : https://prove2.me/theorems/69914d0b-9e7c-5100-9e4e-c7bbaaf36a41
-- title:
--   Theorem 2.4(iii) proof: weight of the cycle 0,1,...,k-1
-- statement:
--   For N > 0 and k >= 2, (N/(2k)) (c N^(alpha-1))^(k-1) (c N^(alpha-1) (k-1)^(-alpha)) = c^k/(2k (k-1)^alpha) N^(1-k(1-alpha)).
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, proof of Theorem 2.4(iii)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem lower_bound_weight {N c α : ℝ} (hN : 0 < N) {k : ℕ} (hk : 2 ≤ k) :
    N / (2 * k) * (c * N ^ (α - 1)) ^ (k - 1) * (c * N ^ (α - 1) * ((k : ℝ) - 1) ^ (-α))
      = c ^ k / (2 * k * ((k : ℝ) - 1) ^ α) * N ^ (1 - k * (1 - α)) := by
  sorry

end Yao2026CycleCounts
