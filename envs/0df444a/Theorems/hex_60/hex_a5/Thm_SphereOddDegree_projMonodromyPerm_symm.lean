-- Prove2me | Theorems.hex_60.hex_a5.Thm_SphereOddDegree_projMonodromyPerm_symm
-- name    : SphereOddDegree.projMonodromyPerm_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:58:54.305739+00:00
-- url     : https://prove2.me/theorems/60a5af06-8e41-5f90-99fa-1197c1d875ad
-- title:
--   Sphere Odd Degree: proj Monodromy Perm symm
-- statement:
--   The monodromy permutation of the reverse loop is the inverse permutation:
--   `projMonodromyPerm (γ.symm) = (projMonodromyPerm γ)⁻¹`. This is the inverse law
--   of the fibre permutation action of `π₁(RP n, x)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L259-L263
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L259-L263

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromyPerm_symm (n : ℕ) {x : RP n}
    (γ : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n γ.symm = (projMonodromyPerm n γ)⁻¹ := by sorry
