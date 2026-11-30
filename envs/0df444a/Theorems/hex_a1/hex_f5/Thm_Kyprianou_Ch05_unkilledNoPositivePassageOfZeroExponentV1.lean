-- Prove2me | Theorems.hex_a1.hex_f5.Thm_Kyprianou_Ch05_unkilledNoPositivePassageOfZeroExponentV1
-- name    : Kyprianou.Ch05.unkilledNoPositivePassageOfZeroExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:02:56.192784+00:00
-- url     : https://prove2.me/theorems/a1f57590-70a1-544e-b60a-ceb200ff290f
-- title:
--   An unkilled subordinator with zero exponent at one never crosses a positive level
-- statement:
--   An unkilled subordinator with zero exponent at one never crosses a positive level
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledNoPositivePassageOfZeroExponentV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hzero : Phi 1 = 0) :
    ∀ᵐ w ∂P, ∀ x : Real, 0 < x → ¬ PassageFinite Y death x w := by sorry
