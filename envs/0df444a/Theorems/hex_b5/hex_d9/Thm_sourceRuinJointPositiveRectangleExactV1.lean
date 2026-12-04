-- Prove2me | Theorems.hex_b5.hex_d9.Thm_sourceRuinJointPositiveRectangleExactV1
-- name    : sourceRuinJointPositiveRectangleExactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:54:02.680723+00:00
-- url     : https://prove2.me/theorems/b5d9bcae-e63b-5046-bb5b-cfd3dfbb6070
-- title:
--   sourceRuinJointPositiveRectangleExactV1
-- statement:
--   Automatically extracted helper theorem sourceRuinJointPositiveRectangleExactV1 from oversized parent candidate 27a9d12660a697ecd3155c4a2c9008bc787afef25d12abd06fa841175e4f95a3.
-- source:
--   candidate-decomposition:b10e06ab-6838-42af-bf44-3219dffb3e55:27a9d12660a697ecd3155c4a2c9008bc787afef25d12abd06fa841175e4f95a3

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set

theorem sourceRuinJointPositiveRectangleExactV1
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
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1))) :
    ∀ x a z : ℝ, 0 < x → 0 < a → 0 < z →
      (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
        a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
        z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w}).toReal =
      ((1 - (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) /
        |∫ w, X 1 w ∂P|) * ∫ y : ℝ in Ioi (x+a+z), (Pi (Ioi y)).toReal := by sorry
