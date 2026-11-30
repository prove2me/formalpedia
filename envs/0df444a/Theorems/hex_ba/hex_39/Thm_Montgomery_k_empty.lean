-- Prove2me | Theorems.hex_ba.hex_39.Thm_Montgomery_k_empty
-- name    : Montgomery.k_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:59.308723+00:00
-- url     : https://prove2.me/theorems/ba39312f-1cbc-5608-ada0-320e29edce2f
-- title:
--   Montgomery: k empty
-- statement:
--   The Montgomery construction uses the k empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L155-L166
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L155-L166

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

theorem Montgomery.k_empty : k G part ∅ = 1 := by sorry
