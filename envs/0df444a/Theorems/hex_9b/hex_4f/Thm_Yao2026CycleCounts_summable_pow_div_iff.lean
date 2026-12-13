-- Prove2me | Theorems.hex_9b.hex_4f.Thm_Yao2026CycleCounts_summable_pow_div_iff
-- name    : Yao2026CycleCounts.summable_pow_div_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:16.625001+00:00
-- url     : https://prove2.me/theorems/9b4fa5f2-8f3d-57ad-982f-4748730daa0d
-- title:
--   Proposition 2.5 (series): sum_k mu^k/(2k) < infinity iff mu < 1
-- statement:
--   For mu > 0, sum_k mu^k/(2k) converges exactly when mu < 1.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Proposition 2.5

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem summable_pow_div_iff {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℕ => μ ^ k / (2 * k)) ↔ μ < 1 := by
  sorry

end Yao2026CycleCounts
