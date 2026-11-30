-- Prove2me | Theorems.hex_4e.hex_23.Thm_SphereOddDegree_projLiftPath_apply_one_eq_of_homotopicRel
-- name    : SphereOddDegree.projLiftPath_apply_one_eq_of_homotopicRel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:58:18.358358+00:00
-- url     : https://prove2.me/theorems/4e23c10b-a620-5321-b818-cc1ac70902d3
-- title:
--   Sphere Odd Degree: proj Lift Path apply one eq of homotopic Rel
-- statement:
--   Paths homotopic rel endpoints lift, from a common start point, to paths with
--   the same endpoint. This is `IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel`
--   specialised to `proj n`; it is the endpoint-invariance underlying the
--   well-definedness of `projMonodromy`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L204-L208
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L204-L208

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projLiftPath_apply_one_eq_of_homotopicRel (n : ℕ)
    {γ₀ γ₁ : C(unitInterval, RP n)} (hh : γ₀.HomotopicRel γ₁ {0, 1}) (e : Sphere n)
    (h₀ : γ₀ 0 = proj n e) (h₁ : γ₁ 0 = proj n e) :
    projLiftPath n γ₀ e h₀ 1 = projLiftPath n γ₁ e h₁ 1 := by sorry
