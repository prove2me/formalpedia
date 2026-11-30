-- Prove2me | Theorems.hex_50.hex_c5.Thm_Kyprianou_Ch06_Bridges_positiveRealPartJointInverseClockExponentV2
-- name    : Kyprianou.Ch06.Bridges.positiveRealPartJointInverseClockExponentV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:58:38.956791+00:00
-- url     : https://prove2.me/theorems/50c51e61-8d94-5063-bafd-8f3bcdc13233
-- title:
--   Positive real part of the joint inverse-clock exponent
-- statement:
--   A strictly positive real time discount and nonnegative real parts of the additional time and height discounts give a joint killed inverse-clock exponent with strictly positive real part.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Theorems.hex_11.hex_88.Thm_Kyprianou_Ch06_Bridges_positiveComplexInverseClockTimeExponentV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.positiveRealPartJointInverseClockExponentV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (hp : 0 < p) (alpha beta k0 kb : Complex)
    (ha : 0 ≤ alpha.re) (hb : 0 ≤ beta.re)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):Real)) ∂P) =
      Complex.exp (-↑(s:Real)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):Real) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
      Complex.exp (-↑(s:Real)*kb)) :
    0 < kb.re := by
  sorry
