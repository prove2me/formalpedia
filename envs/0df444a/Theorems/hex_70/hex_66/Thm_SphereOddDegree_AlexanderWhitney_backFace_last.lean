-- Prove2me | Theorems.hex_70.hex_66.Thm_SphereOddDegree_AlexanderWhitney_backFace_last
-- name    : SphereOddDegree.AlexanderWhitney.backFace_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:20.495988+00:00
-- url     : https://prove2.me/theorems/7066561f-062e-4ce6-b571-c4d41a22e4f7
-- title:
--   Alexander Whitney: back Face last
-- statement:
--   The last vertex of the back `q`-face is `p + q`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L106-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L106-L107

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backFace_last (p q : ℕ) : ((backFace p q).toOrderHom (Fin.last q) : ℕ) = p + q := by sorry
