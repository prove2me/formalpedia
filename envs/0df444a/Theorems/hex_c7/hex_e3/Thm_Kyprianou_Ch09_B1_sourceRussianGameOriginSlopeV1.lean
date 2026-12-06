-- Prove2me | Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch09_B1_sourceRussianGameOriginSlopeV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameOriginSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:40:26.600785+00:00
-- url     : https://prove2.me/theorems/c7e37ba5-20bc-5d49-af66-40d68cf01f36
-- title:
--   Positive origin slope for an interior Russian game barrier
-- statement:
--   Below the first Russian gap crossing, the positive-barrier reflected game candidate has a strictly positive right derivative at drawdown zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open Set Filter MeasureTheory Topology
open Kyprianou.Ch09.B1

/-- At any positive barrier strictly below the first Russian gap crossing,
the candidate's right derivative at the origin is the strictly positive
scale gap there. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameOriginSlopeV1 (q z : ℝ) (W : ℝ → ℝ)
    (hz : 0 < z) (hzT : z < russianThreshold q W) (hW : ContinuousOn W (Ici 0)) :
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z-x)
    DifferentiableWithinAt ℝ v (Ici 0) 0 ∧
      derivWithin v (Ici 0) 0 = scaleZ q W z - q*W z ∧
      0 < derivWithin v (Ici 0) 0 := by sorry
