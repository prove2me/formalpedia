-- Prove2me | Theorems.hex_da.hex_2f.Thm_Scott1980_Neighborhood_isoProj_rel_iff_incl
-- name    : Scott1980.Neighborhood.isoProj_rel_iff_incl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:23:54.908411+00:00
-- url     : https://prove2.me/theorems/da2fe314-3d9c-4238-a509-55adee82861e
-- title:
--   Neighborhood: iso Proj rel iff incl
-- statement:
--   **`isoProj`'s relation at raw indices reduces to a single reindexed inclusion.** `m := eIdx P a`
--   is always a valid witness (`e P (eIdx P a) = P.X a` by involutivity), and any *other* witness `m`
--   with `P.X a = e P m` forces `Yc P (eIdx P a) = Yc P m` (via `embed_eq_iff_raw_code` and
--   `eIdx_involutive`), so it gives no new information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L104-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L104-L118

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoProj_rel_iff_incl {b a : ℕ} :
    (isoProj P).rel (Yc P b) (P.X a) ↔ Yc P b ⊆ Yc P (eIdx P a) := by sorry
