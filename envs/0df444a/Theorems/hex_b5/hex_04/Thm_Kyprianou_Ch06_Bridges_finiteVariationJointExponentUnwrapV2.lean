-- Prove2me | Theorems.hex_b5.hex_04.Thm_Kyprianou_Ch06_Bridges_finiteVariationJointExponentUnwrapV2
-- name    : Kyprianou.Ch06.Bridges.finiteVariationJointExponentUnwrapV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:01:49.143234+00:00
-- url     : https://prove2.me/theorems/b5047057-113f-5320-a3ed-ef1760f5735d
-- title:
--   Equality of finite-variation joint exponentials determines their normalised exponents
-- statement:
--   Use the bounded clamped line segment between zero and any pair of frequencies. Dominate the complex exponential minus one by a constant times the truncated first-moment kernel. Continuity of the integral and uniqueness of lifts through the complex exponential covering map remove the integer multiple of 2πi.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteVariationJointExponentUnwrapV2 (M N : Measure (NNReal × Real))
    (hM : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) M)
    (hN : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) N)
    (heq : ∀ v t : Real,
      Complex.exp (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      Complex.exp (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N)) :
    ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      (∫ z, Complex.exp (Complex.I *
        (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N) := by
  sorry
