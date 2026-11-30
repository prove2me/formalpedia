-- Prove2me | Theorems.hex_8b.hex_cf.Thm_Kyprianou_Ch06_convexLaplaceExponentInfimumSlope
-- name    : Kyprianou.Ch06.convexLaplaceExponentInfimumSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:43:38.880216+00:00
-- url     : https://prove2.me/theorems/8bcf16ff-1f92-5f43-b68a-ee7fb62b265d
-- title:
--   Infimum secant slope of a convex exponent is the right mean slope
-- statement:
--   The right derivative of the positive exponential moment function at zero is also the limiting logarithmic secant slope and its infimum on the positive axis.
-- source:
--   Kyprianou (2006), Exercise 6.5; convexity of the Laplace exponent.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem convexLaplaceExponentInfimumSlope (psi M : ℝ → ℝ) (m : ℝ)
    (h0 : psi 0 = 0) (hM : ∀ q : ℝ, 0 ≤ q → M q = Real.exp (psi q))
    (hc : ConvexOn ℝ (Ici 0) psi)
    (hlim : Tendsto (fun q : ℝ => (M q-1)/q)
      (nhdsWithin 0 (Ioi 0)) (nhds m)) :
    Tendsto (fun q : ℝ => psi q/q) (nhdsWithin 0 (Ioi 0)) (nhds m) ∧
      sInf ((fun q : ℝ => psi q/q) '' Ioi 0) = m := by
  sorry
end Kyprianou.Ch06
