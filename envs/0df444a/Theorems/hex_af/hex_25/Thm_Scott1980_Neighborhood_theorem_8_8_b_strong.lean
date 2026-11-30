-- Prove2me | Theorems.hex_af.hex_25.Thm_Scott1980_Neighborhood_theorem_8_8_b_strong
-- name    : Scott1980.Neighborhood.theorem_8_8_b_strong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:23:07.848249+00:00
-- url     : https://prove2.me/theorems/af258c4c-74b9-4448-b701-518cafdb9674
-- title:
--   Neighborhood: theorem 8 8 b strong
-- statement:
--   **`theorem_8_8_b`, strengthened.** For any effectively given `D` (via `P`), there is a
--   *single* computable projection pair `i : D → U`, `j : U → D` directly (no intermediate isomorphic
--   copy): compose `isoInj`/`isoProj` (the code-level iso, computable) with `DprimeUCode`'s own projection pair
--   into `U` (Theorem 8.8(b)(vii), computable).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L153-L167
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L153-L167

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.theorem_8_8_b_strong :
    ∃ (i : ApproximableMap D U) (j : ApproximableMap U D),
      j.comp i = idMap D ∧ i.comp j ≤ idMap U ∧
        IsComputableMap P UComputablePresentation i ∧
        IsComputableMap UComputablePresentation P j := by sorry
