-- Prove2me | Theorems.hex_70.hex_0f.Thm_Kyprianou_Ch07_centeredUnitBoundedNoCreepFriendlyIdentitiesV1
-- name    : Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:19:30.867968+00:00
-- url     : https://prove2.me/theorems/700fd1ca-856e-521d-8877-918d8e09775b
-- title:
--   Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1 from oversized parent candidate 5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2.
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

theorem Kyprianou.Ch07.centeredUnitBoundedNoCreepFriendlyIdentitiesV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hSupport : Pi (Icc (-1) 1)ᶜ = 0)
    (hMeanInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (muUp muDown : Measure ℝ), ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume) := by sorry
