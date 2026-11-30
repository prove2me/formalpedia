-- Prove2me | Theorems.hex_86.hex_89.Thm_Kyprianou_Ch06_Bridges_continuousComplexPowerDividedDifferenceV2
-- name    : Kyprianou.Ch06.Bridges.continuousComplexPowerDividedDifferenceV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:31:11.773077+00:00
-- url     : https://prove2.me/theorems/86899a27-76b4-5cb3-a4f1-6b6a628b7924
-- title:
--   Continuous complex power and divided difference on the unit interval
-- statement:
--   For positive real part of the exponent, the complex power extends continuously to zero. Its divided difference extends continuously to one by the derivative of complex power there. The exponential substitution follows from the real logarithm.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.continuousComplexPowerDividedDifferenceV2 (a : Complex) (ha : 0 < a.re) :
    ∃ P G : C(Set.Icc (0 : Real) 1,Complex),
      (∀ x, P x = (↑(x : Real) : Complex)^a) ∧
      (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) ∧
      G ⟨1,by norm_num⟩ = -a ∧
      (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t → (x : Real) = Real.exp (-t) →
        P x = Complex.exp (-a*(t : Complex))) := by
  sorry
