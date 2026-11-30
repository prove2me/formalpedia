-- Prove2me | Theorems.hex_be.hex_c3.Thm_SphereOddDegree_classifyingHom_surjective
-- name    : SphereOddDegree.classifyingHom_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:12:33.100133+00:00
-- url     : https://prove2.me/theorems/bec39cb2-e1c9-5fc9-8929-544d7340308f
-- title:
--   Sphere Odd Degree: classifying Hom surjective
-- statement:
--   **Surjectivity of the monodromy classifying character.** For `n ≥ 1`, the
--   classifying homomorphism `classifyingHom n x : π₁(RP n, x) → Multiplicative (ZMod 2)`
--   of the double cover `proj n : S^n → RP n` is surjective. This is the honest
--   nontriviality statement of *Route A* toward `α ∈ H¹(RPⁿ; F₂)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L125-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyNontrivial.lean#L125-L146

import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Mathlib.Analysis.Normed.Module.Connected
import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.classifyingHom_surjective (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    Function.Surjective (classifyingHom n x) := by sorry
