-- Prove2me | Theorems.hex_7d.hex_79.Thm_SphereOddDegree_sum_split_char2
-- name    : SphereOddDegree.sum_split_char2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:28.148546+00:00
-- url     : https://prove2.me/theorems/7d79e00d-2c1b-5c85-a772-95f15b9e749f
-- title:
--   Sphere Odd Degree: sum split char2
-- statement:
--   **Abstract characteristic-two sum split.** If a function `L` on
--   `Fin (p+q+2)` matches `A` on the front block `k ≤ p`, matches `B` on the back
--   block `k > p`, and the two endpoints `A (last)` and `B 0` coincide, then in a
--   2-torsion abelian group `∑ L = ∑ A + ∑ B` (the endpoints cancel mod 2).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L229-L255
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L229-L255

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.sum_split_char2 {M : Type} [AddCommGroup M] (htwo : ∀ x : M, x + x = 0)
    (p q : ℕ) (L : Fin (p + q + 2) → M) (A : Fin (p + 2) → M) (B : Fin (q + 2) → M)
    (hle : ∀ k : Fin (p + q + 2), (hk : k.val ≤ p) → L k = A ⟨k.val, by omega⟩)
    (hgt : ∀ k : Fin (p + q + 2), (hk : p < k.val) → L k = B ⟨k.val - p, by have := k.isLt; omega⟩)
    (hend : A (Fin.last (p + 1)) = B 0) :
    ∑ k, L k = (∑ i, A i) + ∑ j, B j := by sorry
