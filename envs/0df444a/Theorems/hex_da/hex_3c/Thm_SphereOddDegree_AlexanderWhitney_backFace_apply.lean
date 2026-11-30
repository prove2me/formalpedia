-- Prove2me | Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
-- name    : SphereOddDegree.AlexanderWhitney.backFace_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:42.134125+00:00
-- url     : https://prove2.me/theorems/da3cdedf-3476-56d7-b3e6-2ab25f90cc10
-- title:
--   Alexander Whitney: back Face apply
-- statement:
--   The Alexander Whitney construction uses the back Face apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L92-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L92-L93

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backFace_apply (p q : ℕ) (i : Fin (q + 1)) :
    ((backFace p q).toOrderHom i : ℕ) = i.val + p := by sorry

attribute [defeq] SphereOddDegree.AlexanderWhitney.backFace_apply
