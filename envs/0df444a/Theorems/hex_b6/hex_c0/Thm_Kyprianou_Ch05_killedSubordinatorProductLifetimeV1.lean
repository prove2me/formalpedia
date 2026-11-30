-- Prove2me | Theorems.hex_b6.hex_c0.Thm_Kyprianou_Ch05_killedSubordinatorProductLifetimeV1
-- name    : Kyprianou.Ch05.killedSubordinatorProductLifetimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:52:02.492012+00:00
-- url     : https://prove2.me/theorems/b6c08f4d-a5e9-55b3-aa37-a8518a511ec1
-- title:
--   killedSubordinatorProductLifetimeV1
-- statement:
--   On the product of the original path probability space and an independent exponential lifetime probability space, the lifted path remains a subordinator. Its new death time has the prescribed survival law and is independent of the path.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedSubordinatorProductLifetimeV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha : ℝ) (ha : 0 < alpha)
    (hQ : ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-alpha*(t : ℝ)))) :
    IsKilledSubordinator (P.prod Q) (fun t (p : Omega × WithTop NNReal) => Y t p.1)
      Prod.snd alpha := by sorry
