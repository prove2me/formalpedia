-- Prove2me | Theorems.hex_db.hex_11.Thm_SphereOddDegree_AlexanderWhitney_backFace_succ_square
-- name    : SphereOddDegree.AlexanderWhitney.backFace_succ_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:29.490679+00:00
-- url     : https://prove2.me/theorems/db111538-a37b-49d6-8806-19a2422b798d
-- title:
--   Alexander Whitney: back Face succ square
-- statement:
--   **Back commuting square.** The bottom face map `δ 0` intertwines the back
--   faces `backFace p q` and `backFace p (q+1)`: both routes `⦋q⦌ ⟶ ⦋p+q+1⦌` send
--   `i ↦ i + p + 1`. This is the first-face simplicial identity for the back faces
--   that enters the chain-map identity of the AW diagonal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L153-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L153-L165

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backFace_succ_square (p q : ℕ) :
    SimplexCategory.δ 0 ≫ backFace p (q + 1) = backFace p q ≫ SimplexCategory.δ 0 := by sorry
