-- Prove2me | Theorems.hex_66.hex_9c.Thm_P06_ProjectedSplitRectangleCover
-- name    : P06_ProjectedSplitRectangleCover
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T08:41:03.76365+00:00
-- url     : https://prove2.me/theorems/669c3319-922b-5a0b-9c68-e8a543f2fdf7
-- title:
--   Separator-indexed rectangles survive existential projection and bound equality relations
-- statement:
--   Suppose constraints are split into left-only and right-only parts, together with separator clauses each satisfiable from separator variables, the left side, or the right side. After any independent existential projections of the two sides, the resulting relation is exactly a union of rectangles indexed by an assignment to separator variables and one side bit per separator clause. For finite separator sets there are 2^(s+c) such keys, where s is the number of separator variables and c the number of separator clauses. If the projected relation is exactly equality on a finite set X, then |X| ≤ 2^(s+c). In particular an equality relation on k Boolean bits requires s+c ≥ k. This is a separator/communication component; it does not establish a treewidth bound for arbitrary encodings or an IPS lower bound.
-- source:
--   P06 graph-encoding research record, 2026-12-15; separator rectangle component. Standard rectangle-cover arguments are not claimed as original.

import Definitions.hex_e0.hex_de.Def_P06_SeparatorRectangleModel

theorem P06_ProjectedSplitRectangleCover {L R S CS X : Type*} [Fintype S] [Fintype CS] [Fintype X]
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X) :
    TreewidthEncoding.SeparatorProjectionStatement leftBase rightBase sOnly leftLit rightLit leftObs rightObs := by sorry
