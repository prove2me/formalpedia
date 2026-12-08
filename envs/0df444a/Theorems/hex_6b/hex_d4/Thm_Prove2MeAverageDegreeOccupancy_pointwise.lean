-- Prove2me | Theorems.hex_6b.hex_d4.Thm_Prove2MeAverageDegreeOccupancy_pointwise
-- name    : Prove2MeAverageDegreeOccupancy.pointwise
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:26.482418+00:00
-- url     : https://prove2.me/theorems/6bd40eca-d747-5bfb-99bb-ba32dc9cbf65
-- title:
--   Pointwise Lambert W bound including average degree two
-- statement:
--   For a nonempty finite triangle-free simple graph and fugacity 0 < t ≤ 1, the hard-core occupancy fraction is at least the divided difference of W(td) and W(2t) at the average degree d and 2. At d = 2 the lower bound is t exp(−W(2t))/(1 + W(2t)). [Original source](https://arxiv.org/pdf/2503.10002v2#page=10) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/buys-van-den-heuvel-kang-occupancy/REVIEW.md)
-- source:
--   Buys–van den Heuvel–Kang, Triangle-free graphs with the fewest independent sets, Conjecture 12 and Conjecture 12 redux, https://arxiv.org/pdf/2503.10002v2#page=10

import Definitions.hex_5a.hex_09.Def_Prove2MeAverageDegreeOccupancy

open Prove2MeAverageDegreeOccupancy

open scoped BigOperators

theorem Prove2MeAverageDegreeOccupancy.pointwise {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : TriangleFree G) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    let d := avgDegree G
    (if d = 2 then t * Real.exp (-W (2*t)) / (1 + W (2*t))
     else (W (t*d) - W (2*t)) / (d-2)) ≤ occupancy G t := by sorry
