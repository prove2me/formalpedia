-- Prove2me | Theorems.hex_53.hex_42.Thm_Yao2026CycleCounts_prop21_poisson
-- name    : Yao2026CycleCounts.prop21_poisson
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:51.413788+00:00
-- url     : https://prove2.me/theorems/5342e655-8b75-53dd-91df-740a15cab6e8
-- title:
--   Proposition 2.1: the degree converges to Poisson(lambda)
-- statement:
--   For c > 0 and 0 < alpha < 1, P(deg 0 = j) tends to e^(-lambda) lambda^j / j! for every j, where lambda = 2^alpha c/(1-alpha).
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Proposition 2.1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem prop21_poisson {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => probDegree (n + 1) c α j) atTop (𝓝 (poissonPMF (lam c α) j)) := by
  sorry

end Yao2026CycleCounts
