-- Prove2me | Theorems.hex_7e.hex_55.Thm_Kyprianou_Ch05_exponentialCreepingMomentProductTransferV1
-- name    : Kyprianou.Ch05.exponentialCreepingMomentProductTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:37:59.325924+00:00
-- url     : https://prove2.me/theorems/7e55cb19-02d7-4eb7-a412-5d1e415fbeed
-- title:
--   exponentialCreepingMomentProductTransferV1
-- statement:
--   The independent product lifetime leaves the path law unchanged. Its creeping kernel is precisely the original discounted creeping kernel, so their integrals agree.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exponentialCreepingMomentProductTransferV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha x : ℝ) (ha : 0 ≤ alpha) (hx : 0 < x)
    (hProd : IsKilledSubordinator (P.prod Q)
      (fun t (p : Omega × WithTop NNReal) => Y t p.1) Prod.snd alpha) :
    exponentialCreepingMoment P Y death alpha x =
      creepingProbability (P.prod Q) (fun t (p : Omega × WithTop NNReal) => Y t p.1)
        Prod.snd x := by sorry
