-- Prove2me | Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
-- name    : Kyprianou.Ch06.spitzerMeshAverageIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:35:07.080757+00:00
-- url     : https://prove2.me/theorems/a3342d21-217b-5974-85c4-18a0f319e61e
-- title:
--   Exact mesh-averaged occupation identity
-- statement:
--   Exact Tonelli and linear change of variables for averaging geometrically sampled occupation sums over a dyadic interval of mesh sizes.
-- source:
--   Kyprianou (2006), Exercise 6.8, independent mesh-averaging proof

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem spitzerMeshAverageIdentity (f : Real → ENNReal) (hf : Measurable f) (a : Real) (ha : 0<a) :
    (∫⁻ h in Icc a (2*a), ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h) ∂volume) =
    ∫⁻ t, (∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      then ENNReal.ofReal (1/(n+1:Real)^2) else 0)*f t ∂volume := by
  sorry
end Kyprianou.Ch06
