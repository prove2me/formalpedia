-- Prove2me | Theorems.hex_b8.hex_ec.Thm_Montgomery_load_const
-- name    : Montgomery.load_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:13:21.551621+00:00
-- url     : https://prove2.me/theorems/b8ecc8b1-23c1-4255-aabe-9abeb9bce3d8
-- title:
--   Montgomery: load const
-- statement:
--   The Montgomery construction uses the load const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L377-L378
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L377-L378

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

theorem Montgomery.load_const (c : ℝ) (p q : V) : load r G (fun _ => c) p q = c * zPair r G p q := by sorry
