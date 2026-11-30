-- Prove2me | Theorems.hex_87.hex_94.Thm_SphereOddDegree_AlexanderWhitney_frontFace_succ
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:11.726132+00:00
-- url     : https://prove2.me/theorems/8794c767-4f20-42cd-8053-2c5082bc10cf
-- title:
--   Alexander Whitney: front Face succ
-- statement:
--   **Front recursion.** Extending the back length by one is the same as
--   post-composing the front face with the top face map `δ (last)`, i.e. adding the
--   new top vertex `p+q+1` that the front face never reaches.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L138-L147
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L138-L147

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_succ (p q : ℕ) :
    frontFace p (q + 1) = frontFace p q ≫ SimplexCategory.δ (Fin.last (p + q + 1)) := by sorry
