-- Prove2me | Theorems.hex_ae.hex_06.Thm_Scott1980_Neighborhood_comp_isComputable
-- name    : Scott1980.Neighborhood.comp_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:57:29.556856+00:00
-- url     : https://prove2.me/theorems/ae067f8b-7d51-54f2-8e13-6ae19d937e28
-- title:
--   Neighborhood: comp is Computable
-- statement:
--   **Proposition 7.3 (Scott 1981, PRG-19) — composition of computable maps is computable.** For
--   `X (g∘f) Z ↔ ∃ Y, X f Y ∧ Y g Z`, surjectivity of the middle presentation `Q` lets the witness `Y`
--   range over indices `l` (`Y = Yₗ`); the resulting `∃ l, Xₙ f Yₗ ∧ Yₗ g Zₖ` is recursively enumerable
--   by reindexing (`REPred.comp`), conjunction (`REPred.and`), and existential projection
--   (`REPred.proj`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L90-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L90-L108

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.comp_isComputable {U : NeighborhoodSystem γ}
    {P : ComputablePresentation V} {Q : ComputablePresentation W} {R : ComputablePresentation U}
    {f : ApproximableMap V W} {g : ApproximableMap W U}
    (hf : IsComputableMap P Q f) (hg : IsComputableMap Q R g) :
    IsComputableMap P R (g.comp f) := by sorry
