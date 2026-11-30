-- Prove2me | Theorems.hex_b3.hex_52.Thm_SphereOddDegree_classifyingHom_eq_one_iff
-- name    : SphereOddDegree.classifyingHom_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:58:23.04664+00:00
-- url     : https://prove2.me/theorems/b3524078-f354-49f9-b84a-adf9c881fec0
-- title:
--   Sphere Odd Degree: classifying Hom eq one iff
-- statement:
--   **Faithfulness of the classifying character.** The classifying character is
--   trivial on a class `a` iff the monodromy permutation of its underlying loop is
--   the identity: the `ZMod 2` value loses no information about the two-sheet
--   monodromy. (This uses `permToZMod2_eq_one_iff` on the two-element fibre.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L263-L266
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L263-L266

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHom_eq_one_iff (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHom n x a = 1 ↔ projMonodromyHom n x a = 1 := by sorry
