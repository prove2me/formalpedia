-- Prove2me | Theorems.hex_a1.hex_20.Thm_SphereOddDegree_classifyingHomAb_surjective
-- name    : SphereOddDegree.classifyingHomAb_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:14.387425+00:00
-- url     : https://prove2.me/theorems/a120e814-5d07-5181-b768-aa9a25471d7d
-- title:
--   Sphere Odd Degree: classifying Hom Ab surjective
-- statement:
--   **Surjectivity / nontriviality of the abelianized character.** For `n ≥ 1`,
--   the abelianized monodromy classifying character is surjective onto
--   `Multiplicative (ZMod 2)`. Equivalently, the abelianization of `π₁(RP n, x)`
--   (i.e. `H₁(RP n; ℤ)` by Hurewicz) has a nontrivial `ZMod 2`-valued character — the
--   honest nontriviality statement on the `H₁` side of Route A.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L75-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L75-L79

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHomAb_surjective (n : ℕ) (hn : 1 ≤ n) (x : RP n) :
    Function.Surjective (classifyingHomAb n x) := by sorry
