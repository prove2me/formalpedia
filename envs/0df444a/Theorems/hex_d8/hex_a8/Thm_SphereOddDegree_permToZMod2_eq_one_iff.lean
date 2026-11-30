-- Prove2me | Theorems.hex_d8.hex_a8.Thm_SphereOddDegree_permToZMod2_eq_one_iff
-- name    : SphereOddDegree.permToZMod2_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:35.998784+00:00
-- url     : https://prove2.me/theorems/d8a88351-9062-5b9a-9b71-7d4a2c96e056
-- title:
--   Sphere Odd Degree: perm To ZMod2 eq one iff
-- statement:
--   On a two-element type the parity character is trivial exactly on the identity
--   permutation: `permToZMod2 p = 1 ↔ p = 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L193-L196
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L193-L196

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.permToZMod2_eq_one_iff {α : Type*} [Finite α] (h : Nat.card α = 2)
    (p : Equiv.Perm α) : permToZMod2 p = 1 ↔ p = 1 := by sorry
