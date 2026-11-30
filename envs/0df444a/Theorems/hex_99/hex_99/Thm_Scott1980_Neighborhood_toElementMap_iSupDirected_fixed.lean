-- Prove2me | Theorems.hex_99.hex_99.Thm_Scott1980_Neighborhood_toElementMap_iSupDirected_fixed
-- name    : Scott1980.Neighborhood.toElementMap_iSupDirected_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:48:23.845891+00:00
-- url     : https://prove2.me/theorems/99994b57-20d9-54ef-a8bb-524b97cd3766
-- title:
--   Neighborhood: to Element Map i Sup Directed fixed
-- statement:
--   The sup of a directed family of `a`-fixed elements is again `a`-fixed: `a` is continuous
--   (`toElementMap_iSupDirected`), so `a` applied to the sup is the sup of `a` applied pointwise, which
--   is the original family by `hfix`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L229-L236
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L229-L236

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}

theorem Scott1980.Neighborhood.toElementMap_iSupDirected_fixed {I : Type u} [Nonempty I] (d : I → E.Element)
    (hdir : ∀ i j, ∃ k, d i ≤ d k ∧ d j ≤ d k) (hfix : ∀ i, a.toElementMap (d i) = d i) :
    a.toElementMap (iSupDirected d hdir) = iSupDirected d hdir := by sorry
