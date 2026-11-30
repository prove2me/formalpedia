-- Prove2me | Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
-- name    : SphereOddDegree.projMonodromyHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:04.504512+00:00
-- url     : https://prove2.me/theorems/c348a7ea-4a27-5d64-9293-118a94e67c24
-- title:
--   Sphere Odd Degree: proj Monodromy Hom apply
-- statement:
--   The homomorphism `projMonodromyHom` sends a class to the monodromy
--   permutation of its underlying loop.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L292-L294
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L292-L294

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromyHom_apply (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) :
    projMonodromyHom n x a = projMonodromyPerm n (FundamentalGroup.toPath a) := by sorry

attribute [defeq] SphereOddDegree.projMonodromyHom_apply
