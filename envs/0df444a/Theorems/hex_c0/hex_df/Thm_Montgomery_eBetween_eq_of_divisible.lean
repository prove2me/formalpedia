-- Prove2me | Theorems.hex_c0.hex_df.Thm_Montgomery_eBetween_eq_of_divisible
-- name    : Montgomery.eBetween_eq_of_divisible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:54.376481+00:00
-- url     : https://prove2.me/theorems/c0dfc6ae-8e15-44f7-bf07-414f10aec7a7
-- title:
--   Montgomery: e Between eq of divisible
-- statement:
--   The Montgomery construction uses the e Between eq of divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L49-L54
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L49-L54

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

theorem Montgomery.eBetween_eq_of_divisible (hdiv : Divisible G part) {i j l : Fin r} (hj : j ≠ i)
    (hl : l ≠ i) : eBetween G part i j = eBetween G part i l := by sorry
