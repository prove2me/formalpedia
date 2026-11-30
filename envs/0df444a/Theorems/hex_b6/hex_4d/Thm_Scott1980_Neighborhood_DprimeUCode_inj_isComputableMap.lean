-- Prove2me | Theorems.hex_b6.hex_4d.Thm_Scott1980_Neighborhood_DprimeUCode_inj_isComputableMap
-- name    : Scott1980.Neighborhood.DprimeUCode_inj_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:22:16.823191+00:00
-- url     : https://prove2.me/theorems/b64d7ee8-63f5-4c35-86b1-70eaa2ab0708
-- title:
--   Neighborhood: Dprime UCode inj is Computable Map
-- statement:
--   **The injection `i : D'' → U` is computable.** `i`'s relation `Yc P n \, i \, UX m` reduces to
--   the raw code-level subset test `UX (YseqCode P n) ⊆ UX m`, decidable by reindexing
--   `UComputablePresentation.incl_computable` along `YseqCode P` in the first argument.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L49-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L49-L62

import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DprimeUCode_inj_isComputableMap :
    IsComputableMap (DprimeUCodePresentation P) UComputablePresentation
      (DprimeUCode_subsystem P).inj := by sorry
