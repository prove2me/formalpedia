-- Prove2me | Theorems.hex_5c.hex_8b.Thm_Kyprianou_Ch06_actualInverseClockDiscountedMeshMixedMoment
-- name    : Kyprianou.Ch06.actualInverseClockDiscountedMeshMixedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:31:23.766036+00:00
-- url     : https://prove2.me/theorems/5c8b690b-a392-5b1b-a0f1-c0dc6ac98b93
-- title:
--   Actual ladder inverse has the mixed discounted next-mesh moment
-- statement:
--   For admissible local time, the discounted time at the next ladder level paired with the running height at the current level has the product of the one-step time exponent and the current-level time-height exponential marginal. This is the killed ladder increment regeneration obligation; the case p=0 describes pure lifetime killing.
-- source:
--   Kyprianou (2006), Exercises 6.5 and 6.7; geometric killing on the ladder local-time mesh.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem actualInverseClockDiscountedMeshMixedMoment
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p beta k0 kb : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ beta)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Real.exp (-(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℝ) else Real.exp (-p*((tau.untopD 0:NNReal):ℝ) -
          beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(s:ℝ)*kb)) :
    ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:ℝ) else
          Real.exp (-p*((tauNext.untopD 0:NNReal):ℝ) -
            beta*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-h*k0)*Real.exp (-h*kb)^n := by
  sorry
end Kyprianou.Ch06
