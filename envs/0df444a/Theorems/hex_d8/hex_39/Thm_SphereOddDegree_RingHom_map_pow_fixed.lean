-- Prove2me | Theorems.hex_d8.hex_39.Thm_SphereOddDegree_RingHom_map_pow_fixed
-- name    : SphereOddDegree.RingHom.map_pow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:27.065631+00:00
-- url     : https://prove2.me/theorems/d839a9ed-bc50-4780-9806-79deecc3477c
-- title:
--   Ring Hom: map pow fixed
-- statement:
--   A ring homomorphism fixes the powers of any fixed point: `φ a = a ⟹
--   φ(aⁿ) = aⁿ`. The cohomology pullback `fbar^*` will be such a ring map once the
--   cohomology-level cup product exists; this is then the verbatim final step.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L41-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L41-L42

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.RingHom.map_pow_fixed {R : Type*} [Semiring R] (φ : R →+* R) {a : R}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by sorry
