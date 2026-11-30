-- Prove2me | Theorems.hex_88.hex_14.Thm_Scott1980_Neighborhood_Proposition77_inSharp_isComputable
-- name    : Scott1980.Neighborhood.Proposition77.inSharp_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:19:53.663676+00:00
-- url     : https://prove2.me/theorems/8814f9e1-91b7-57df-9ab6-51124b851dec
-- title:
--   Proposition77: in Sharp is Computable
-- statement:
--   **Proposition 7.7 (Scott 1981, PRG-19) — `λx. x^§` is computable.**
--   `Xₙ (λx.x^§) V_k ↔ V_{2n+1} ⊆ V_k` (`embZero Xₙ ⊆ V_k`), a recursive slice of the inclusion
--   decider for `D^§`, hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L98-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L98-L108

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.inSharp_isComputable (P : ComputablePresentation D) :
    IsComputableMap P (dsharpPresentation P hD) (inSharpMap hD) := by sorry
