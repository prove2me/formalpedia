-- Prove2me | Theorems.hex_77.hex_72.Thm_SphereOddDegree_classifyingHomAb_of
-- name    : SphereOddDegree.classifyingHomAb_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:01:14.008064+00:00
-- url     : https://prove2.me/theorems/77729dae-5ee4-5565-9237-d93b4b3bb92c
-- title:
--   Sphere Odd Degree: classifying Hom Ab of
-- statement:
--   The abelianized character restricts to `classifyingHom` on the image of a
--   fundamental-group class under `Abelianization.of`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L60-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L60-L62

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHomAb_of (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHomAb n x (Abelianization.of a) = classifyingHom n x a := by sorry
