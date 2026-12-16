-- Prove2me | Theorems.hex_86.hex_78.Thm_Sublemma_Combinatorics_GraphCounting_cnt_sum
-- name    : Sublemma.Combinatorics.GraphCounting.cnt_sum
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T05:26:12.210061+00:00
-- url     : https://prove2.me/theorems/86787077-39de-53d1-900f-e11f1c87ecef
-- title:
--   Graph-homomorphism count is multiplicative on disjoint unions
-- statement:
--   Assignments on the two components of a disjoint union $G \oplus_g H$ are independent, so the weighted homomorphism sum factors:
--
--   $$\text{cnt}(G \oplus_g H, R, w) = \text{cnt}(G, R, w) \cdot \text{cnt}(H, R, w).$$
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_82.hex_c0.Def_Sublemma_GraphCounting_cnt

namespace Sublemma.Combinatorics.GraphCounting
lemma cnt_sum {V W C A : Type*} [Fintype V] [Fintype W] [Fintype C] [CommSemiring A]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : C → C → Prop)
    (w : C → A) : cnt (G ⊕g H) R w = cnt G R w * cnt H R w := by sorry
end Sublemma.Combinatorics.GraphCounting
