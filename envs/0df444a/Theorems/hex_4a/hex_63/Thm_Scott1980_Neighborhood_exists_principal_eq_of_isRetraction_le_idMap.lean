-- Prove2me | Theorems.hex_4a.hex_63.Thm_Scott1980_Neighborhood_exists_principal_eq_of_isRetraction_le_idMap
-- name    : Scott1980.Neighborhood.exists_principal_eq_of_isRetraction_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:14.424266+00:00
-- url     : https://prove2.me/theorems/4a63f700-9916-5c3a-9755-48de97b67de7
-- title:
--   Neighborhood: exists principal eq of is Retraction le id Map
-- statement:
--   **Scott's compactness-reflection fact.** If `e.symm(w')` is a *principal* (finite) element of
--   `F`, then `e.symm(w')`'s image `.1` in `E` need not be principal; the content here is the converse
--   direction: **pulling a genuinely principal element of `F` back through `e.symm` always lands on a
--   principal element of `E`.** The key step lifts compactness across the retraction: any `E`-directed
--   family bounding `(e.symm(↑Y)).1` from above can be replaced (applying the continuous, idempotent
--   `a`) by an `a`-fixed directed family with the same sup-relationship, and `a ≤ idMap E` (`a` is a
--   *projection*, not just a retraction) is exactly what lets the bound transfer back down.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L343-L377
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L343-L377

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)

theorem Scott1980.Neighborhood.exists_principal_eq_of_isRetraction_le_idMap (ha_ret : IsRetraction a)
    (ha_proj : a ≤ idMap E) {Y : Set β} (hY : F.mem Y) :
    ∃ (X : Set α) (hX : E.mem X), (e.symm (F.principal hY)).1 = E.principal hX := by sorry
