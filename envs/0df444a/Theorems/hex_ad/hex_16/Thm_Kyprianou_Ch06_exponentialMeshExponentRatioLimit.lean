-- Prove2me | Theorems.hex_ad.hex_16.Thm_Kyprianou_Ch06_exponentialMeshExponentRatioLimit
-- name    : Kyprianou.Ch06.exponentialMeshExponentRatioLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:10:04.63841+00:00
-- url     : https://prove2.me/theorems/ad16505d-8004-5adc-8bdd-a442132562dd
-- title:
--   Exponential mesh ratio converges to the exponent ratio
-- statement:
--   The ratio of two exponential killing increments converges to the ratio of their rates as the positive mesh tends to zero.
-- source:
--   Kyprianou (2006), Chapter 6, ladder processes and Exercise 6.6/6.7.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem exponentialMeshExponentRatioLimit (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun h : ℝ => (1 - Real.exp (-h*a))/(1 - Real.exp (-h*b)))
      (nhdsWithin 0 (Ioi 0)) (nhds (a/b)) := by
  sorry
end Kyprianou.Ch06
