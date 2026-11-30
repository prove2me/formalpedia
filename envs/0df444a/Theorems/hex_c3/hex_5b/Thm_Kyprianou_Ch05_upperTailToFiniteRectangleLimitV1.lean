-- Prove2me | Theorems.hex_c3.hex_5b.Thm_Kyprianou_Ch05_upperTailToFiniteRectangleLimitV1
-- name    : Kyprianou.Ch05.upperTailToFiniteRectangleLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:40:07.343169+00:00
-- url     : https://prove2.me/theorems/c35bd464-46d3-4719-99dd-b93d04b4c86b
-- title:
--   Convergence of upper tails implies finite rectangle mass convergence
-- statement:
--   Convergence of upper tails implies finite rectangle mass convergence
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.upperTailToFiniteRectangleLimitV1 {I : Type} (l : Filter I) (M : I → ProbabilityMeasure (Real × Real))
    (R : ProbabilityMeasure (Real × Real))
    (a A b c : Real) (ha : a < A)
    (h1 : Tendsto (fun i => ((M i : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)
      l (nhds (((R : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)))
    (h2 : Tendsto (fun i => ((M i : Measure (Real × Real)) (Ioi A ×ˢ Ico b c)).toReal)
      l (nhds (((R : Measure (Real × Real)) (Ioi A ×ˢ Ico b c)).toReal))) :
    Tendsto (fun i => M i (Ioc a A ×ˢ Ico b c)) l (nhds (R (Ioc a A ×ˢ Ico b c))) := by sorry
