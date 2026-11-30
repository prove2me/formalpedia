-- Prove2me | Theorems.hex_c7.hex_38.Thm_SphereOddDegree_projMonodromy_mk_of_lift
-- name    : SphereOddDegree.projMonodromy_mk_of_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:12:10.844759+00:00
-- url     : https://prove2.me/theorems/c7383228-e3ff-593e-944b-c309f277c7d1
-- title:
--   Sphere Odd Degree: proj Monodromy mk of lift
-- statement:
--   **Monodromy via an explicit lift.** If `Γ` is a continuous lift of the path
--   `γ` (i.e. `proj n ∘ Γ = γ` pointwise) starting at the fibre point `e`, then the
--   monodromy of the homotopy class `⟦γ⟧` sends `e` to the endpoint `Γ 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L72-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L72-L84

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromy_mk_of_lift (n : ℕ) {x y : RP n} (γ : Path x y)
    (e : proj n ⁻¹' {x}) (Γ : C(unitInterval, Sphere n))
    (hΓ : proj n ∘ Γ = γ) (hΓ0 : Γ 0 = (e : Sphere n)) :
    (projMonodromy n (⟦γ⟧ : Path.Homotopic.Quotient x y) e : Sphere n) = Γ 1 := by sorry
