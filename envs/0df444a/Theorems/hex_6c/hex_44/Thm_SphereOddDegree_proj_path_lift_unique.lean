-- Prove2me | Theorems.hex_6c.hex_44.Thm_SphereOddDegree_proj_path_lift_unique
-- name    : SphereOddDegree.proj_path_lift_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:59.356879+00:00
-- url     : https://prove2.me/theorems/6c44a4bc-7284-5ac3-ba76-d93c610e605f
-- title:
--   Sphere Odd Degree: proj path lift unique
-- statement:
--   Uniqueness of path lifts for the double cover: two continuous lifts of the
--   same path that agree at a single point are equal. This is
--   `IsCoveringMap.eq_of_comp_eq` specialised to `proj n` over the (preconnected)
--   unit interval.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L186-L190
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L186-L190

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.proj_path_lift_unique (n : ℕ) {Γ₁ Γ₂ : C(unitInterval, Sphere n)}
    (h₁ : proj n ∘ Γ₁ = proj n ∘ Γ₂) (t : unitInterval) (ht : Γ₁ t = Γ₂ t) :
    Γ₁ = Γ₂ := by sorry
