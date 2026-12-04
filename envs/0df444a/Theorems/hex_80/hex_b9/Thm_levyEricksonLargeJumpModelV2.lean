-- Prove2me | Theorems.hex_80.hex_b9.Thm_levyEricksonLargeJumpModelV2
-- name    : levyEricksonLargeJumpModelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:34.255145+00:00
-- url     : https://prove2.me/theorems/80b9e344-ae3d-562b-9871-d955c65e62f9
-- title:
--   Equal-law normalized large-jump clock model when the Lévy mean is undefined
-- statement:
--   Construct the equal-law Lévy–Itô model by replacing the large-jump component with a compound-Poisson driver of rate equal to the mass outside the unit interval, and keep the continuous Gaussian and compensated small-jump processes as the finite-mean remainder. Normalize both clock and remainder on this space, and transfer the signed mark moments.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2, Lévy–Itô construction and Erickson tail tests

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem levyEricksonLargeJumpModelV2
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    ∃ (Xi : Type) (hmXi : MeasurableSpace Xi),
      letI := hmXi
      ∃ (Q : Measure Xi) (hQ : IsProbabilityMeasure Q),
        letI := hQ
        ∃ (Y : NNReal → Xi → Real) (W : Nat → Xi → Real),
          (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧
          (∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
          (∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
          P.map (fun w t => X t w) = Q.map (fun w t => Y t w) ∧
          (∀ n, Measurable (W n)) ∧ iIndepFun W Q ∧
          (∀ n, Q.map (W n) = Q.map (W 0)) ∧
          Q.map (W 0) = (M univ)⁻¹ • M ∧ HasUndefinedIIDMarkMean (Q.map (W 0)) ∧
          (∀ᵐ w ∂ Q, ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g r : NNReal → Real)
            (c K : Real), 0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧
            (∀ n, N (T n) = n) ∧ (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |r t| ≤ K) ∧
            ∀ t, Y t w/(t:Real) = g t * iidMarkAverage W (N t) w + r t) := by
  sorry
