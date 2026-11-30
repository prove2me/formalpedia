-- Prove2me | Theorems.hex_80.hex_cf.Thm_SphereOddDegree_classifyingHom_ne_one_iff
-- name    : SphereOddDegree.classifyingHom_ne_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:14.253675+00:00
-- url     : https://prove2.me/theorems/80cfc527-63d4-5f83-b148-2ab265fd6a3d
-- title:
--   Sphere Odd Degree: classifying Hom ne one iff
-- statement:
--   The classifying character is *nontrivial* on a class `a` iff the monodromy of
--   its underlying loop swaps the two sheets, i.e. it is fixed-point-free on the
--   fibre. This is the loop-level meaning of `classifyingHom n x a ≠ 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L271-L283
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L271-L283

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHom_ne_one_iff (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHom n x a ≠ 1 ↔ ∀ e, projMonodromyPerm n (FundamentalGroup.toPath a) e ≠ e := by sorry
