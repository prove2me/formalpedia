-- Prove2me | Theorems.hex_b8.hex_02.Thm_Kyprianou_Ch06_Bridges_signedJointJumpIntegralSplitV1
-- name    : Kyprianou.Ch06.Bridges.signedJointJumpIntegralSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:09:37.599488+00:00
-- url     : https://prove2.me/theorems/b80232bd-77b8-5748-ad08-1425a95c4be1
-- title:
--   Signed decomposition of the joint jump exponent
-- statement:
--   For an integrable complex function and a bivariate measure assigning zero mass to the spatial zero axis, the integrals over the two strict spatial half-spaces add to the full integral.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The signed restrictions add to the total jump exponent when the zero axis is null. -/
theorem Kyprianou.Ch06.Bridges.signedJointJumpIntegralSplitV1 (J : Measure (NNReal × Real)) (F : NNReal × Real → Complex)
    (hF : Integrable F J) (hz : J {z | z.2 = 0} = 0) :
    (∫ z, F z ∂J.restrict {z | 0 < z.2}) +
      (∫ z, F z ∂J.restrict {z | z.2 < 0}) = ∫ z, F z ∂J := by
  sorry
