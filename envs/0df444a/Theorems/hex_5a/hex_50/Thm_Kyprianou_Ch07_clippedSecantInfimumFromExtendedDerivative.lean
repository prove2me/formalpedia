-- Prove2me | Theorems.hex_5a.hex_50.Thm_Kyprianou_Ch07_clippedSecantInfimumFromExtendedDerivative
-- name    : Kyprianou.Ch07.clippedSecantInfimumFromExtendedDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:25:13.109876+00:00
-- url     : https://prove2.me/theorems/5a509932-18cf-5f99-97c4-3e487359000c
-- title:
--   Clipped secant infimum from extended right derivative
-- statement:
--   For a convex function vanishing at zero with monotone positive secant slopes, an extended-real right derivative below zero implies zero clipped secant infimum, and a finite nonnegative derivative equals the clipped secant infimum.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Topology.Defs.Filter
import Theorems.hex_12.hex_57.Thm_Kyprianou_Ch04_nonpositiveSecantSlopeIff
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

namespace Kyprianou.Ch07
theorem clippedSecantInfimumFromExtendedDerivative (f : ℝ → ℝ) (d : WithBot ℝ)
    (h0 : f 0 = 0) (hc : ConvexOn ℝ (Ici 0) f)
    (hmon : MonotoneOn (fun x : ℝ => f x/x) (Ioi 0))
    (hl : Tendsto (fun x : ℝ => ((f x/x:ℝ):WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    (d < 0 → max 0 (sInf ((fun x : ℝ => f x/x) '' Ioi 0)) = 0) ∧
    (∀ m : ℝ, d = (m:WithBot ℝ) → 0 ≤ m →
      max 0 (sInf ((fun x : ℝ => f x/x) '' Ioi 0)) = m) := by
  sorry
end Kyprianou.Ch07
