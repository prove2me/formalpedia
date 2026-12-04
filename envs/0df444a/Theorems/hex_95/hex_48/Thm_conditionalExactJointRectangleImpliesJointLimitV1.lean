-- Prove2me | Theorems.hex_95.hex_48.Thm_conditionalExactJointRectangleImpliesJointLimitV1
-- name    : conditionalExactJointRectangleImpliesJointLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:51:06.66805+00:00
-- url     : https://prove2.me/theorems/9548661e-fab8-52af-8fdb-35415dacabf1
-- title:
--   From exact positive rectangles to the joint ruin limit
-- statement:
--   For a spectrally positive process of negative mean whose jump tail has index −(α+1), the exact positive overshoot and pre-jump rectangle law with the calibrated survival coefficient implies the claimed joint conditional limit.
-- source:
--   Kyprianou (2006), Chapters 7 and 8: positive rectangle ruin law

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_44.hex_6c.Thm_Kyprianou_Ch07_ruinIntegratedTailAsymptotic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Filter Set
open MeasureTheory Filter
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open Classical

theorem conditionalExactJointRectangleImpliesJointLimitV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1)))
    (hRect : ∀ x a z : ℝ, 0 < x → 0 < a → 0 < z →
      (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
        a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
        z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w}).toReal =
      ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
        |∫ w, X 1 w ∂P|) * ∫ y : ℝ in Ioi (x+a+z), (Pi (Ioi y)).toReal) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    ∀ u v : Real, 0 < u → 0 < v →
       Tendsto (fun x : Real =>
         (P {omega | omega ∈ ruin x ∧
             u < overshoot x omega / (x / alpha) ∧
             v < (-prejump x omega) / (x / alpha)}).toReal /
           (P (ruin x)).toReal)
         atTop (nhds ((1 + (u + v) / alpha) ^ (-alpha))) := by sorry
