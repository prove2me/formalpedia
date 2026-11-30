-- Prove2me | Theorems.hex_57.hex_c5.Thm_Scott1980_Neighborhood_principal_isComputableElement
-- name    : Scott1980.Neighborhood.principal_isComputableElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:57.935371+00:00
-- url     : https://prove2.me/theorems/57c5c019-3cfd-5dad-8c7f-c96204cab5a2
-- title:
--   Neighborhood: principal is Computable Element
-- statement:
--   **Every finite (principal) element is computable** (Scott's remark after 7.2: "If `y` were
--   finite, the set of indices would be recursive"). For the finite element `↑Xₙ`, the index set
--   `{m ∣ Xₙ ⊆ Xₘ}` is a recursive slice of `incl_computable` (fix the first index to `n` by the
--   primitive-recursive reindex `m ↦ ⟨n, m⟩`), hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L132-L141
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L132-L141

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.principal_isComputableElement (P : ComputablePresentation V) (n : ℕ) :
    IsComputableElement P (V.principal (P.mem_X n)) := by sorry
