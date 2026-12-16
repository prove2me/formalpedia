-- Prove2me | Theorems.hex_c0.hex_1b.Thm_Sublemma_MO_mo_462557_v2
-- name    : Sublemma.MO.mo_462557_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:01.069825+00:00
-- url     : https://prove2.me/theorems/c01ba1e8-94c8-5a02-b7c5-ab62f2d8e059
-- title:
--   A closed six-segment path through the cube vertices
-- statement:
--   Construct a closed polygonal path in $\mathbb Q^3$ with six nondegenerate segments, no two having the same unordered endpoints, that passes through all eight vertices of $\{0,1\}^3$.
-- source:
--   https://mathoverflow.net/questions/462557

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_42.hex_14.Def_Sublemma_Defs_mo_462557

set_option autoImplicit false

open Sublemma.Defs.mo_462557

namespace Sublemma.MO
theorem mo_462557_v2 : ∃ v : Fin 7 → Point,
    v 0 = v 6 ∧
    (∀ i : Fin 6, v i.castSucc ≠ v i.succ) ∧
    (∀ i j : Fin 6, i ≠ j →
      ¬ ((v i.castSucc = v j.castSucc ∧ v i.succ = v j.succ) ∨
         (v i.castSucc = v j.succ ∧ v i.succ = v j.castSucc))) ∧
    (∀ x y z : Fin 2, ∃ i : Fin 6, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      pointOn v i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ))) := by sorry
end Sublemma.MO
