-- Prove2me | Theorems.hex_7c.hex_04.Thm_SphereOddDegree_GradedCupPullback_pull_pow
-- name    : SphereOddDegree.GradedCupPullback.pull_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:08.629129+00:00
-- url     : https://prove2.me/theorems/7c04e096-db81-5ad9-894f-8c23c7bba63b
-- title:
--   Graded Cup Pullback: pull pow
-- statement:
--   **Pullback preserves powers.** `pull(xⁿ) = (pull x)ⁿ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L84-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L84-L87

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}

theorem SphereOddDegree.GradedCupPullback.pull_pow (G : GradedCupPullback A) (x : A 1) :
    ∀ n, G.pull (G.pow x n) = G.pow (G.pull x) n
  := by sorry
