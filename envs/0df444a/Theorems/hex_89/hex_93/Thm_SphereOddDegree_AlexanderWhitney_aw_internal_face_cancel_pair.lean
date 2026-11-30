-- Prove2me | Theorems.hex_89.hex_93.Thm_SphereOddDegree_AlexanderWhitney_aw_internal_face_cancel_pair
-- name    : SphereOddDegree.AlexanderWhitney.aw_internal_face_cancel_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:48.878235+00:00
-- url     : https://prove2.me/theorems/8993a8c3-7e86-5e54-ba6a-ce7cb11e83d8
-- title:
--   Alexander Whitney: aw internal face cancel pair
-- statement:
--   **Endpoint cancellation pair.** The front endpoint (top face of the front
--   `(p+1)`-block) and the back endpoint (bottom face of the back `(q+1)`-block)
--   produce the *same* front/back restriction pair `(frontFace p (q+1), backFace
--   (p+1) q)`. In the signed Leibniz sum these two contributions carry opposite signs
--   and cancel; over `ZMod 2` they coincide and cancel mod 2.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L229-L234
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L229-L234

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.aw_internal_face_cancel_pair (p q : ℕ) :
    (SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫ awCastLeft p q
        = frontFace p (q + 1))
      ∧ (SimplexCategory.δ 0 ≫ backFace p (q + 1)
          = backFace (p + 1) q ≫ awCastLeft p q) := by sorry
