-- Prove2me | Theorems.hex_d1.hex_9e.Thm_SphereOddDegree_AlexanderWhitney_frontFace_last
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:41.686643+00:00
-- url     : https://prove2.me/theorems/d19ebf09-db3f-4577-8579-a66b25bdc28d
-- title:
--   Alexander Whitney: front Face last
-- statement:
--   The last vertex of the front `p`-face is `p`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L96-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L96-L96

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_last (p q : ℕ) : ((frontFace p q).toOrderHom (Fin.last p) : ℕ) = p := by sorry
