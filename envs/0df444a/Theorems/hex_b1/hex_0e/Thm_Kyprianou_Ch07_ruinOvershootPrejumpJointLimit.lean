-- Prove2me | Theorems.hex_b1.hex_0e.Thm_Kyprianou_Ch07_ruinOvershootPrejumpJointLimit
-- name    : Kyprianou.Ch07.ruinOvershootPrejumpJointLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T21:23:11.355034+00:00
-- url     : https://prove2.me/theorems/b10e06ab-6838-42af-bf44-3219dffb3e55
-- title:
--   Theorem 7.16(ii): joint Pareto limit for ruin overshoot and pre-ruin position
-- statement:
--   Derive the exact two-dimensional conditional overshoot and pre-ruin position limit from the quintuple law and regularly varying Lévy jump tails, retaining the actual path left limit.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16 parts (i) and (ii), printed p. 204; original PDF p. 213. Exact standalone source conjunct of published Chapter 7 theorem 356dccb0-7890-47ae-8c8c-17297f2edcfa.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.ruinOvershootPrejumpJointLimit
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
         atTop (nhds ((1 + (u + v) / alpha) ^ (-alpha))) := by
  sorry
