-- Prove2me | Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
-- name    : P2M_SphereOddDegree___up_nat_cd9fe0aa319d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:30.907706+00:00
-- url     : https://prove2.me/theorems/bdc3e22a-349d-4916-a366-c81e6935b2f6
-- title:
--   P2 M Sphere Odd Degree   up nat cd9fe0aa319d: P2 M Sphere Odd Degree   up nat cd9fe0aa319d
-- statement:
--   The Koszul sign of `ComplexShape.up ℕ` at index `n` is `(-1)^n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L82-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L82-L82

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
open SphereOddDegree

theorem P2M_SphereOddDegree___up_nat_cd9fe0aa319d (n : ℕ) : (ComplexShape.up ℕ).ε n = (-1 : ℤˣ) ^ n := by sorry

alias «SphereOddDegree».«ε_up_nat» := P2M_SphereOddDegree___up_nat_cd9fe0aa319d

attribute [defeq] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
