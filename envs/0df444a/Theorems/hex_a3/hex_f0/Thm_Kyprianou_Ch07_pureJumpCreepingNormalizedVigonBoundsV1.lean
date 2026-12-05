-- Prove2me | Theorems.hex_a3.hex_f0.Thm_Kyprianou_Ch07_pureJumpCreepingNormalizedVigonBoundsV1
-- name    : Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T08:36:52.032489+00:00
-- url     : https://prove2.me/theorems/a3f0d742-8f80-5f09-a50e-8e09462a3a21
-- title:
--   Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1 from oversized parent candidate 188472b162cdbbe204b91f4b5a05b4ac7cddf43bc1460ccb43dbf89ebdf2e1ac.
-- source:
--   candidate-decomposition:369b8a4d-841b-504a-8498-85706332bf7b:188472b162cdbbe204b91f4b5a05b4ac7cddf43bc1460ccb43dbf89ebdf2e1ac

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hCreep : 0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) :
    ∃ (PiPos PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ) (d : ℝ) (c C D : NNReal),
      0 < d ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      Measurable Aminus ∧
      Pi.restrict (Ioc 0 1) ≤ PiPos.restrict (Ioc 0 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 → d ≤ Aplus t ∧ 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        ENNReal.ofReal (Aminus t) ≤ (C : ENNReal) *
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) ≤
          (D : ENNReal) * (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi)) ∧
      (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos)
        ≤ ENNReal.ofReal (Aplus 1) := by sorry
