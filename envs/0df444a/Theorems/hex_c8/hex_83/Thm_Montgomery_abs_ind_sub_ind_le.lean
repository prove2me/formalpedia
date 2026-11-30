-- Prove2me | Theorems.hex_c8.hex_83.Thm_Montgomery_abs_ind_sub_ind_le
-- name    : Montgomery.abs_ind_sub_ind_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:38:36.191263+00:00
-- url     : https://prove2.me/theorems/c8835fff-7295-4cb0-a021-5a4d126bba95
-- title:
--   Montgomery: abs ind sub ind le
-- statement:
--   The Montgomery construction uses the abs ind sub ind le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L59-L61
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Gadgets.lean#L59-L61

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.abs_ind_sub_ind_le (P Q : Prop) [Decidable P] [Decidable Q] :
    |ind P - ind Q| ≤ ind (P ∨ Q) := by sorry
