-- Prove2me | Theorems.hex_57.hex_92.Thm_quintupleJumpLawAsPrePassageOccupationV1
-- name    : quintupleJumpLawAsPrePassageOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:15:46.040474+00:00
-- url     : https://prove2.me/theorems/57921af4-447a-5ade-b82b-044915a036fb
-- title:
--   quintupleJumpLawAsPrePassageOccupationV1
-- statement:
--   Automatically extracted helper theorem quintupleJumpLawAsPrePassageOccupationV1 from oversized parent candidate 63e0c920080a36209c323263a68b1ef070eb2df869fc4db7cd44ac14baab4cb2.
-- source:
--   candidate-decomposition:aea4c7ed-4d67-448e-b38c-170a239bddcd:63e0c920080a36209c323263a68b1ef070eb2df869fc4db7cd44ac14baab4cb2

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Filter Classical Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

theorem quintupleJumpLawAsPrePassageOccupationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft) :
    ∀ x : Real, 0 < x →
      ∀ (At As : Set NNReal) (Au Av Ay : Set Real),
      MeasurableSet At → MeasurableSet As →
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      (∀ u : Real, u ∈ Au → 0 < u) →
      (∀ v : Real, v ∈ Av → 0 ≤ v) →
      (∀ y : Real, y ∈ Ay → 0 ≤ y ∧ y ≤ x) →
      P {omega | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
        let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x omega
        let g := lastMaximumContactBeforeUpcrossing X x omega
        let high := maximumBeforeUpcrossing X x omega
        Kyprianou.Ch05.PassageFinite X lifetime x omega ∧
        (tau - g) ∈ At ∧ g ∈ As ∧
        (X tau omega - x) ∈ Au ∧
        (x - Xleft tau omega) ∈ Av ∧
        (x - high) ∈ Ay} =
      ∫⁻ omega, ∫⁻ u : Real in Set.Ioi 0,
        let t := Real.toNNReal u
        let g := sSup {r : NNReal | r < t ∧ X r omega = Kyprianou.Ch06.runningMaximum X r omega}
        let high := sSup {h : Real | ∃ r : NNReal, r < t ∧ h = X r omega}
        let drawdown := high - Xleft t omega
        if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ drawdown ∧
           (x - high) ∈ Ay ∧ (x - high + drawdown) ∈ Av
        then Pi {z : Real |
           0 < z - (x - high + drawdown) ∧ z - (x - high + drawdown) ∈ Au}
        else 0 ∂volume ∂P := by sorry
