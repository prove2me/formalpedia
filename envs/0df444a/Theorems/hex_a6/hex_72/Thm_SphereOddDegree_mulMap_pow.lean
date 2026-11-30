-- Prove2me | Theorems.hex_a6.hex_72.Thm_SphereOddDegree_mulMap_pow
-- name    : SphereOddDegree.mulMap_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:00.506304+00:00
-- url     : https://prove2.me/theorems/a6721702-4db8-4f94-9c2d-7f0fe4f3a086
-- title:
--   Sphere Odd Degree: mul Map pow
-- statement:
--   A multiplicative, unital self-map of a monoid preserves powers:
--   `φ(aⁿ) = (φ a)ⁿ`. (Unbundled form, for use before a `MonoidHom` is available.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L19-L23
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L19-L23

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.mulMap_pow {M : Type*} [Monoid M] {φ : M → M}
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hone : φ 1 = 1) (a : M) :
    ∀ n, φ (a ^ n) = (φ a) ^ n
  := by sorry
