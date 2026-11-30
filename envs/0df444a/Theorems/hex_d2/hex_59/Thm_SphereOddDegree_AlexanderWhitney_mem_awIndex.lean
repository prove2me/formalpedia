-- Prove2me | Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
-- name    : SphereOddDegree.AlexanderWhitney.mem_awIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:19.921598+00:00
-- url     : https://prove2.me/theorems/d2596360-d602-59d2-a694-2b576134b39a
-- title:
--   Alexander Whitney: mem aw Index
-- statement:
--   The Alexander Whitney construction uses the mem aw Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L218-L219
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L218-L219

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.mem_awIndex {n : ℕ} {pq : ℕ × ℕ} : pq ∈ awIndex n ↔ pq.1 + pq.2 = n := by sorry
