-- Prove2me | Theorems.hex_92.hex_10.Thm_Montgomery_card_cl_superset
-- name    : Montgomery.card_cl_superset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:51:49.219449+00:00
-- url     : https://prove2.me/theorems/9210286b-af4e-50fd-be00-4c3909234500
-- title:
--   Montgomery: card cl superset
-- statement:
--   The cliques of `cl I` containing `s ∈ cl I₀` are the cliques of `cl (I \ I₀)` in the common
--   neighbourhood of `s`, plus `s`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L85-L133
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L85-L133

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.card_cl_superset (hG : IsPartite G part) {I I₀ : Finset (Fin r)} (hI : I₀ ⊆ I)
    {s : Finset V} (hs : s ∈ cl G part I₀) :
    #{K ∈ cl G part I | s ⊆ K} = #{T ∈ cl G part (I \ I₀) | ∀ t ∈ T, ∀ a ∈ s, G.Adj a t} := by sorry
