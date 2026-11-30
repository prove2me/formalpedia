-- Prove2me | Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
-- name    : SphereOddDegree.GradedCupPullback.pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:03.724842+00:00
-- url     : https://prove2.me/theorems/7147f1f8-25b1-4ade-a1f9-7f6f630a7e78
-- title:
--   Graded Cup Pullback: pow succ
-- statement:
--   The Graded Cup Pullback construction uses the pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L80-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L80-L81

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}

theorem SphereOddDegree.GradedCupPullback.pow_succ (G : GradedCupPullback A) (x : A 1) (n : ℕ) :
    G.pow x (n + 1) = G.cup (G.pow x n) x := by sorry

attribute [defeq] SphereOddDegree.GradedCupPullback.pow_succ
