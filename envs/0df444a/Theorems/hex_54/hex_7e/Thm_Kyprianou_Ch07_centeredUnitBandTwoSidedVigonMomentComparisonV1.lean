-- Prove2me | Theorems.hex_54.hex_7e.Thm_Kyprianou_Ch07_centeredUnitBandTwoSidedVigonMomentComparisonV1
-- name    : Kyprianou.Ch07.centeredUnitBandTwoSidedVigonMomentComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:52:31.203934+00:00
-- url     : https://prove2.me/theorems/547e47b2-7d23-5c98-8d96-5104c21a5b0c
-- title:
--   Two-sided truncated Vigon moment comparison for centred unit-band pure-jump laws
-- statement:
--   A centred integrable noncompound pure-jump Lévy process with unbounded variation and unit-bounded jumps has two positive monotone truncated ladder moment functions. The ladder drifts are nonnegative, their product is zero and ascending positive drift is equivalent to creeping. Both moment functions satisfy the universal two-sided inverse Vigon bounds with their respective drift terms and positive and reflected negative jump measures.

import Mathlib
import Theorems.hex_b2.hex_4d.Thm_Kyprianou_Ch07_integrableCenteredNoncompoundLevyUnboundedBothSidesV1
import Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0b.hex_cd.Thm_sigmaFiniteOfLevySquareIntegrabilityV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.centeredUnitBandTwoSidedVigonMomentComparisonV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hSupport : Pi (Icc (-1) 1)ᶜ = 0)
    (hMeanInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0) :
    let PiD := Pi.map (fun z : ℝ => -z)
    let c := ENNReal.ofReal ((1/2-Real.exp (-1))/4)
    let C := ENNReal.ofReal (2*Real.exp 1)
    ∃ (Aplus Aminus : ℝ → ℝ) (d e : ℝ),
      0 ≤ d ∧ 0 ≤ e ∧ d*e = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      Monotone Aplus ∧ Monotone Aminus ∧
      (∀ x : ℝ, 0 < x → d ≤ Aplus x ∧ e ≤ Aminus x ∧ 0 < Aplus x ∧ 0 < Aminus x) ∧
      ∀ x : ℝ, 0 ≤ x →
        let Jp := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t * min x t / Aminus t) ∂Pi
        let Jn := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t * min x t / Aplus t) ∂PiD
        ENNReal.ofReal d + c*Jp ≤ ENNReal.ofReal (Aplus x) ∧
        ENNReal.ofReal (Aplus x) ≤ ENNReal.ofReal d + C*Jp ∧
        ENNReal.ofReal e + c*Jn ≤ ENNReal.ofReal (Aminus x) ∧
        ENNReal.ofReal (Aminus x) ≤ ENNReal.ofReal e + C*Jn := by sorry
