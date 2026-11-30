-- Prove2me | Theorems.hex_4c.hex_97.Thm_Kyprianou_Ch06_stableStrictUpwardPassageTransform
-- name    : Kyprianou.Ch06.stableStrictUpwardPassageTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:10:07.300488+00:00
-- url     : https://prove2.me/theorems/4c9711df-bcb7-5fd1-83f2-67338ec716ba
-- title:
--   Stable strict upward passage has the stable inverse power transform
-- statement:
--   The strict upward first-passage discount transform for a spectrally negative stable law is exp(-x q^(1/alpha)) for nonnegative q and x.
-- source:
--   Kyprianou (2006), Chapter 6, ladder processes and Exercise 6.6/6.7.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ProbabilityTheory
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem stableStrictUpwardPassageTransform
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hneg : nu (Ici (0 : ℝ)) = 0)
    (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    (∫ w, let tau := firstEntranceTime X 0 (Ioi x) w
      if tau = ⊤ then (0:ℝ) else Real.exp (-q * (((tau.untopD 0 : NNReal):ℝ))) ∂P)
      = Real.exp (-x * q^(1/alpha)) := by
  sorry
end Kyprianou.Ch06
