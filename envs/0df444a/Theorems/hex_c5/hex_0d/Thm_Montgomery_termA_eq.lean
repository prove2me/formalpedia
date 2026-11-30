-- Prove2me | Theorems.hex_c5.hex_0d.Thm_Montgomery_termA_eq
-- name    : Montgomery.termA_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:52.171798+00:00
-- url     : https://prove2.me/theorems/c50d33e6-fd2a-4ff5-a5f3-5529bc2f6594
-- title:
--   Montgomery: term A eq
-- statement:
--   The Montgomery construction uses the term A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L91-L96
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L91-L96

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.termA_eq (j : Fin r) (u : V) (p : (Fin r → V) × ℝ) :
    termA j u p = p.2 * ind (u ∈ (univ.erase j).image p.1) := by sorry
