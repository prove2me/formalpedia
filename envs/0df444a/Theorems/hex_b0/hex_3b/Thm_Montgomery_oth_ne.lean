-- Prove2me | Theorems.hex_b0.hex_3b.Thm_Montgomery_oth_ne
-- name    : Montgomery.oth_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:04:37.3755+00:00
-- url     : https://prove2.me/theorems/b03b4a55-4382-47d5-b6a6-6df415dfaf6b
-- title:
--   Montgomery: oth ne
-- statement:
--   The Montgomery construction uses the oth ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L70-L75
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L70-L75

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.oth_ne (hr : 2 ≤ r) (i : Fin r) : oth hr i ≠ i := by sorry
