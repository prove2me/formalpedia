-- Prove2me | Theorems.hex_d1.hex_06.Thm_P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_le_c8abf0b2eb37
-- name    : P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_le_c8abf0b2eb37
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:34.066387+00:00
-- url     : https://prove2.me/theorems/d106032e-3e1e-5602-af94-bc2a6d6046ef
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney front Face comp   of le c8abf0b2eb37: P2 M Sphere Odd Degree Alexander Whitney front Face comp   of le c8abf0b2eb37
-- statement:
--   **Internal front face, `k ≤ p`.** Deleting a vertex `k ≤ p` from `σ` and then
--   taking the front `p`-face is the same as taking the front `(p+1)`-face of `σ` and
--   then deleting vertex `k` (reindexed into `⦋p⦌ ⟶ ⦋p+1⦌`), up to the degree cast.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L130-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L130-L139

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_le_c8abf0b2eb37 (p q : ℕ) (k : Fin (p + q + 2)) (hk : k.val ≤ p) :
    frontFace p q ≫ SimplexCategory.δ k
      = SimplexCategory.δ (⟨k.val, by omega⟩ : Fin (p + 2)) ≫ frontFace (p + 1) q
        ≫ awCastLeft p q := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«frontFace_comp_δ_of_le» := P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_le_c8abf0b2eb37
