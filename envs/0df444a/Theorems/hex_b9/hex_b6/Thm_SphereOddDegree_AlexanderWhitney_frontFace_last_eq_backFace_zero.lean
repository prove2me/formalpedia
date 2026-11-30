-- Prove2me | Theorems.hex_b9.hex_b6.Thm_SphereOddDegree_AlexanderWhitney_frontFace_last_eq_backFace_zero
-- name    : SphereOddDegree.AlexanderWhitney.frontFace_last_eq_backFace_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:02.655271+00:00
-- url     : https://prove2.me/theorems/b9b643a9-bf7d-5156-9798-175a669179ad
-- title:
--   Alexander Whitney: front Face last eq back Face zero
-- statement:
--   **Overlap / matching identity.** The last vertex of the front `p`-face and
--   the first vertex of the back `q`-face are the *same* vertex `p` of `⦋p+q⦌`. This
--   single shared vertex is the geometric content of the Alexander–Whitney diagonal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L112-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L112-L115

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontFace_last_eq_backFace_zero (p q : ℕ) :
    (frontFace p q).toOrderHom (Fin.last p) = (backFace p q).toOrderHom 0 := by sorry
