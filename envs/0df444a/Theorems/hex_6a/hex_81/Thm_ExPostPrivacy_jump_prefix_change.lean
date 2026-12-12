-- Prove2me | Theorems.hex_6a.hex_81.Thm_ExPostPrivacy_jump_prefix_change
-- name    : ExPostPrivacy.jump_prefix_change
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:36:54.22399+00:00
-- url     : https://prove2.me/theorems/6a81c13e-f9d2-5fb3-bf85-ca474b000b26
-- title:
--   Change of location on a predictable marked Laplace prefix
-- statement:
--   Fix a positive lower cutoff and an upper cutoff for a marked Laplace jump process. For any predictable nonincreasing clock taking values in this interval, the law of a fixed clipped prefix under a shift $a$ is the corresponding law under shift $b$ weighted by the ratio of Laplace densities at the last observed vector and its selected scale, including repeated scales.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition 4.2. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem jump_prefix_change {d : ℕ} (η U : ℝ) (hη : 0 < η) (hU : η ≤ U)
    (T : Clock d) (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U)
    (a b : Vec d) (n : ℕ) :
    let M := fun u => sequenceLaw T (jumpVector η U) (jumpProduct d η U) u
    (M a).map (clip n) = ((M b).map (clip n)).withDensity (fun y => ENNReal.ofReal
      (Real.exp ((taxicab (y n - b) - taxicab (y n - a)) / T.time n y))) := by sorry

end ExPostPrivacy
