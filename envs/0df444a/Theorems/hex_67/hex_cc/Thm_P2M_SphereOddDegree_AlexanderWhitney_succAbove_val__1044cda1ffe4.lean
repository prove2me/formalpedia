-- Prove2me | Theorems.hex_67.hex_cc.Thm_P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4
-- name    : P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:21.591168+00:00
-- url     : https://prove2.me/theorems/67ccb339-59eb-4cc1-9651-379ae8759154
-- title:
--   P2 M Sphere Odd Degree Alexander Whitney succ Above val  1044cda1ffe4: P2 M Sphere Odd Degree Alexander Whitney succ Above val  1044cda1ffe4
-- statement:
--   The vertex value of `Fin.succAbove k i`: it is `i` if `i < k` and `i + 1`
--   otherwise. This is the arithmetic content of "delete the `k`-th vertex".
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L68-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L68-L73

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4 (n : ℕ) (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i : ℕ) = if i.val < k.val then i.val else i.val + 1 := by sorry

alias «SphereOddDegree».«AlexanderWhitney».«succAbove_val'» := P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4
