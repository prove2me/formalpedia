-- Prove2me | Theorems.hex_92.hex_39.Thm_Yao2026CycleCounts_prop25_summable
-- name    : Yao2026CycleCounts.prop25_summable
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:52.820631+00:00
-- url     : https://prove2.me/theorems/9239fabc-323e-5073-8b68-e1cf4e7b19ab
-- title:
--   Proposition 2.5: sum_k gamma_k < infinity iff lambda < 1
-- statement:
--   For c > 0 and 0 < alpha < 2/3, sum_{k>=3} gamma_k converges exactly when lambda < 1.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Proposition 2.5

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem prop25_summable {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα : α < 2 / 3) :
    Summable (fun k : ℕ => gammaK c α (k + 3)) ↔ lam c α < 1 := by
  sorry

end Yao2026CycleCounts
