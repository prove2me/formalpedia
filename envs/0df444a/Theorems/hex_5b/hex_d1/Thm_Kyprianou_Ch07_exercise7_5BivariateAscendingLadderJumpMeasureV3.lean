-- Prove2me | Theorems.hex_5b.hex_d1.Thm_Kyprianou_Ch07_exercise7_5BivariateAscendingLadderJumpMeasureV3
-- name    : Kyprianou.Ch07.exercise7_5BivariateAscendingLadderJumpMeasureV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:02:01.816077+00:00
-- url     : https://prove2.me/theorems/5bd12f77-5a69-52f3-9c05-58d184c22a14
-- title:
--   Exercise 7.5: bivariate ladder jump measure including subordinators
-- statement:
--   Exercise 7.5: general bivariate ladder jump measure identity on positive height for all non-compound-Poisson Levy processes, including subordinators. The spectrally positive formula additionally requires the surviving descending height to equal its ladder parameter, including at chronological time zero. This normalisation belongs only to the specialised formula; a subordinator has zero descending height and cannot admit that normalisation.
-- source:
--   Kyprianou (2006), Exercise 7.5 p. 208 and solution pp. 339–340; source boundary and descending-height normalisation clarified.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Exercise 7.5: the bivariate ascending ladder jump measure identity,
including subordinators, followed by the spectrally positive
specialisation when the descending height admits unit normalisation. -/
theorem exercise7_5BivariateAscendingLadderJumpMeasureV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (PiAsc Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hAscJumpMeasure : ∀ B : Set (NNReal × Real),
      MeasurableSet B → (0 : NNReal × Real) ∉ B →
      Tendsto (fun h : Real =>
        ENNReal.ofReal (1 / h) *
          (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ B
                then (1 : ENNReal) else 0
              else 0) ∂P))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (PiAsc B)))
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume) :
    ((∀ (At : Set NNReal) (Ah : Set Real),
      MeasurableSet At → MeasurableSet Ah →
      (∀ h : Real, h ∈ Ah → 0 < h) →
      PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
        ∫⁻ zt : NNReal × Real in {zt | zt.1 ∈ At ∧ 0 ≤ zt.2},
          Pi {z : Real | z - zt.2 ∈ Ah} ∂Uhat) ∧
     (Pi (Set.Iio 0) = 0 →
       (∀ᵐ omega ∂P, ∀ s : NNReal,
         let tau := Kyprianou.Ch06.inverseLocalTime Ldown s omega
         tau ≠ ⊤ →
           Kyprianou.Ch06.runningMaximum
             (fun t w => -X t w) (tau.untopD 0) omega = (s : Real)) →
       ∀ (At : Set NNReal) (Ah : Set Real),
       MeasurableSet At → MeasurableSet Ah →
       (∀ h : Real, h ∈ Ah → 0 < h) →
       PiAsc {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah} =
         ∫⁻ theta : Real in Set.Ici 0,
           P {omega | let tau :=
             (Kyprianou.Ch06.inverseLocalTime Ldown
               (Real.toNNReal theta) omega)
             tau ≠ ⊤ ∧ (tau.untopD 0) ∈ At} *
           Pi {z : Real | z - theta ∈ Ah} ∂volume)) := by
  sorry

end Kyprianou.Ch07
