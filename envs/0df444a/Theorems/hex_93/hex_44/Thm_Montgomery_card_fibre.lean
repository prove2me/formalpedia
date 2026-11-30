-- Prove2me | Theorems.hex_93.hex_44.Thm_Montgomery_card_fibre
-- name    : Montgomery.card_fibre
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:09.350586+00:00
-- url     : https://prove2.me/theorems/9344fde0-c1d8-47f1-942f-84f836207eb3
-- title:
--   Montgomery: card fibre
-- statement:
--   In a clique of the blow-up, `x` lies in at most one fibre.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L90-L107
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L90-L107

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.card_fibre {T : Finset (V × Fin r)} (hT : (blowUp G r).IsClique (T : Set (V × Fin r)))
    (x : V) : #{i | (x, i) ∈ T} = if x ∈ T.image Prod.fst then 1 else 0 := by sorry
