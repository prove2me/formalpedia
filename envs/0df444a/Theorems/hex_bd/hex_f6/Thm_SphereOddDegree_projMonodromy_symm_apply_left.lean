-- Prove2me | Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
-- name    : SphereOddDegree.projMonodromy_symm_apply_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:03.078191+00:00
-- url     : https://prove2.me/theorems/bdf6c08e-a570-58c5-815d-8f9842256f35
-- title:
--   Sphere Odd Degree: proj Monodromy symm apply left
-- statement:
--   The reverse path cancels the monodromy on the left: transporting along `γ`
--   and then back along `γ.symm` returns the original fibre point. This is the
--   inverse-path behaviour underlying the bijectivity of monodromy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L233-L237
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L233-L237

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromy_symm_apply_left (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {x}) :
    projMonodromy n γ.symm (projMonodromy n γ e) = e := by sorry
