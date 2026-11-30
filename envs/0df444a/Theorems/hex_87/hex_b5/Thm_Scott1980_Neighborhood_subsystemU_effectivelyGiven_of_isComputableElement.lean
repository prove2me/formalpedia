-- Prove2me | Theorems.hex_87.hex_b5.Thm_Scott1980_Neighborhood_subsystemU_effectivelyGiven_of_isComputableElement
-- name    : Scott1980.Neighborhood.subsystemU_effectivelyGiven_of_isComputableElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:24:39.099343+00:00
-- url     : https://prove2.me/theorems/87b56725-6feb-58e1-908b-f15db8a29bd0
-- title:
--   Neighborhood: subsystem U effectively Given of is Computable Element
-- statement:
--   **Subgoal 6f, main corollary.** If `x` is a computable element of `SubD UComputablePresentation`,
--   then `D'x := toSubsystemSys UComputablePresentation x` is effectively given — completing, for
--   `D = 𝒰`, the second half of Exercise 8.15: computable elements of `SubD UComputablePresentation`
--   correspond to effectively presented domains, presented *relative to* `UComputablePresentation`'s own
--   enumeration (see the 6g note in `arxiv.md` for why the fully general "arbitrary presentation"
--   converse — genuine "uniqueness of computable numberings" — is out of scope).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L1387-L1391
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L1387-L1391

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}
variable (r : ℕ → ℕ) (x : (SubD UComputablePresentation).Element)

theorem Scott1980.Neighborhood.subsystemU_effectivelyGiven_of_isComputableElement
    (hx : IsComputableElement (SubDPresentation UComputablePresentation) x) :
    (toSubsystemSys UComputablePresentation x).IsEffectivelyGiven := by sorry
