-- Prove2me | Theorems.hex_cd.hex_49.Thm_SphereOddDegree_intCast_zmodTwo_mul
-- name    : SphereOddDegree.intCast_zmodTwo_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:53:18.122045+00:00
-- url     : https://prove2.me/theorems/cd498214-7b0b-4f65-b8d0-91b53591050e
-- title:
--   Sphere Odd Degree: int Cast zmod Two mul
-- statement:
--   **Multiplicativity of the reduction.** Reduction mod `2` is a ring hom, so it
--   takes products to products. This is the algebraic shadow of degree
--   multiplicativity `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L64-L66
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L64-L66

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.intCast_zmodTwo_mul (z w : ℤ) :
    ((z * w : ℤ) : ZMod 2) = (z : ZMod 2) * (w : ZMod 2) := by sorry
