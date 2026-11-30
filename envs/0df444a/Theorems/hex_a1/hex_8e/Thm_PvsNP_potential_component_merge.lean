-- Prove2me | Theorems.hex_a1.hex_8e.Thm_PvsNP_potential_component_merge
-- name    : PvsNP.potential_component_merge
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T05:57:55.288085+00:00
-- url     : https://prove2.me/theorems/a18edbb4-6f45-49e7-8e1a-0758e0d34c0c
-- title:
--   One edge constraint merges components by a common potential shift
-- statement:
--   Suppose the possible values of each vertex have the form a free value for its representative plus an offset. Add one difference constraint joining two distinct representatives. The complete solution family is then represented by identifying the second representative with the first and adding one common potential to every old offset in the second component.
-- source:
--   Exact online recognition of hidden parity constraints in a prefix-free MCSP sublanguage.

import Mathlib.Tactic.Abel

set_option autoImplicit false

theorem PvsNP.potential_component_merge {Vertex Root Value : Type}
    [DecidableEq Root] [AddCommGroup Value]
    (rep : Vertex → Root) (offset target : Vertex → Value)
    (u v : Vertex) (difference : Value) (distinct : rep u ≠ rep v) :
    let shift := difference + offset u - offset v
    let nextRep := fun i => if rep i = rep v then rep u else rep i
    let nextOffset := fun i => if rep i = rep v then offset i + shift else offset i
    ((∃ roots : Root → Value, ∀ i, target i = roots (rep i) + offset i) ∧
        target v - target u = difference) ↔
      ∃ roots : Root → Value, ∀ i, target i = roots (nextRep i) + nextOffset i := by sorry
