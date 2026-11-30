-- Prove2me | Theorems.hex_92.hex_5a.Thm_Montgomery_sum_vload_part
-- name    : Montgomery.sum_vload_part
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:59:22.391821+00:00
-- url     : https://prove2.me/theorems/925ab192-6211-5c2b-93da-7988ac3fd5e1
-- title:
--   Montgomery: sum vload part
-- statement:
--   Each clique has one vertex in each part.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L176-L188
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L176-L188

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_vload_part (hG : IsPartite G part) (ψ : Finset V → ℝ) (i : Fin r) :
    ∑ v ∈ P part i, vload r G ψ v = total r G ψ := by sorry
