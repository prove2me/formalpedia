-- Prove2me | Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
-- name    : SphereOddDegree.AlexanderWhitney.awCastLeft_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:46.804319+00:00
-- url     : https://prove2.me/theorems/9397dc31-99da-597f-a357-85a3f8db7e03
-- title:
--   Alexander Whitney: aw Cast Left val
-- statement:
--   The degree cast `awCastLeft` is a relabelling: it preserves vertex values.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L115-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L115-L117

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.awCastLeft_val (p q : ℕ) (x : Fin (p + 1 + q + 1)) :
    (((awCastLeft p q).toOrderHom x : Fin (p + q + 1 + 1)) : ℕ) = x.val := by sorry
