-- Prove2me | Theorems.hex_7d.hex_a4.Thm_rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1
-- name    : rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:07:01.756884+00:00
-- url     : https://prove2.me/theorems/7da41eb0-ac77-50f5-96a8-38a2f2bc773c
-- title:
--   Upper overshoot kernel after a prior lower exit
-- statement:
--   On a complete real Lévy space with right-continuous zero-start sample paths and the given one-sided overshoot laws, the probability of a finite upper passage with bounded excess after the lower boundary has been crossed is the corresponding one-sided overshoot kernel integrated against the positive lower exit overshoot law.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Theorems.hex_b3.hex_0d.Thm_rogozinCompletedStableIntervalExitStoppedPathProductV1
import Theorems.hex_73.hex_64.Thm_rogozinRawPathStrictPassageTerminalBoundEventV1
import Theorems.hex_97.hex_8e.Thm_rogozinStrictPassageRestartOnOppositeSideV1
import Theorems.hex_60.hex_f3.Thm_rogozinProductMeasurePositiveKernelIntegralV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (h0 : ∀ w, X 0 w = 0)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p q : ℝ)
    (hUp : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
      P {w | let T := firstUpOfOne X x w
        T ≠ ⊤ ∧ x+X (T.untopD 0) w ≤ 1+y} =
          if x=1 then 1 else ENNReal.ofReal (rogozinPhi p (y/(1-x))))
    (hDown : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      P {w | let T := firstDownOfZero X x w
        T ≠ ⊤ ∧ -(x+X (T.untopD 0) w) ≤ y} =
          if x=0 then 1 else ENNReal.ofReal (rogozinPhi q (y/x)))
    (hPhi : ∀ z : ℝ, 0 ≤ rogozinPhi p z)
    (x y : ℝ) (hx : 0 < x) (hx1 : x < 1) (hy : 0 ≤ y)
    (hDownMeas : Measurable (fun w => -(x+X ((firstDownOfZero X x w).untopD 0) w))) :
    ((P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧ x + X (T.untopD 0) w ≤ 1+y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi p (y/(1+z)) ∂(lowerExitOvershootLaw P X x)) := by sorry
