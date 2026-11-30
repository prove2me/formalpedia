-- Prove2me | Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
-- name    : SphereOddDegree.inducedOnRPFiberMap_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:03.702126+00:00
-- url     : https://prove2.me/theorems/9041d7fa-8960-5ef2-912c-037d58367733
-- title:
--   Sphere Odd Degree: induced On RPFiber Map coe
-- statement:
--   The underlying point of `inducedOnRPFiberMap` is `f` applied to the
--   underlying point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L336-L338
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L336-L338

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.inducedOnRPFiberMap_coe (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {q : RP n} (e : proj n ⁻¹' {q}) :
    (inducedOnRPFiberMap n f hf e : Sphere n) = f e.1 := by sorry

attribute [defeq] SphereOddDegree.inducedOnRPFiberMap_coe
