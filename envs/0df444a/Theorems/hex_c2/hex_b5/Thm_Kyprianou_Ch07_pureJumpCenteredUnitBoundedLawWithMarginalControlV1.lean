-- Prove2me | Theorems.hex_c2.hex_b5.Thm_Kyprianou_Ch07_pureJumpCenteredUnitBoundedLawWithMarginalControlV1
-- name    : Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:43:15.569205+00:00
-- url     : https://prove2.me/theorems/c2b52166-2b69-5725-bc3f-63941fd2cb88
-- title:
--   Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
-- statement:
--   A pure-jump Lévy process of unbounded variation admits a centred unit-bounded jump modification which retains its original jumps in the unit band, possibly adds finite atoms at either endpoint, and differs in positive marginal Laplace tests by at most R t, uniformly in the Laplace argument.
-- source:
--   candidate-decomposition:3b0eded5-6f19-520e-8f2e-77a5297ac504:5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    ∃ (Omega' : Type) (m' : MeasurableSpace Omega'),
      letI : MeasurableSpace Omega' := m'
      ∃ (Q : Measure Omega') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (Y : NNReal → Omega' → ℝ) (b' : ℝ) (Kp Kn R : NNReal),
        let Pi' := Pi.restrict (Icc (-1) 1) + (Kp : ENNReal) • Measure.dirac 1 + (Kn : ENNReal) • Measure.dirac (-1)
        Kyprianou.Ch06.IsRealLevyProcess Q Y ∧
        ¬ Kyprianou.Ch06.IsCompoundPoissonProcess Q Y ∧
        Kyprianou.Ch06.IsLevyKhintchineTriplet Q Y b' 0 Pi' ∧
        ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi') < ⊤) ∧
        Integrable (Y 1) Q ∧ (∫ w, Y 1 w ∂Q) = 0 ∧
        (∀ (q t : ℝ), 0 ≤ q → 0 < t →
        |(∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) -
         (∫ w, (if 0 < Y t.toNNReal w then 1 - Real.exp (-q * Y t.toNNReal w) else 0) ∂Q)| ≤ (R : ℝ) * t) := by
  sorry
