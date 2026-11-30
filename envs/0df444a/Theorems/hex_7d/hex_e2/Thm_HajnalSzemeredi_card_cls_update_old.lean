-- Prove2me | Theorems.hex_7d.hex_e2.Thm_HajnalSzemeredi_card_cls_update_old
-- name    : HajnalSzemeredi.card_cls_update_old
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T22:44:34.269066+00:00
-- url     : https://prove2.me/theorems/7de2c75a-3cfa-5627-9446-c1a799af3661
-- title:
--   Hajnal Szemeredi: card cls update old
-- statement:
--   The Hajnal Szemeredi construction uses the card cls update old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/hajnal-szemeredi/blob/2a71de73134d10cdfecfe52cec652a386f1aa356/HajnalSzemeredi/Defs.lean#L148-L151
-- source:
--   https://github.com/jtraverso/hajnal-szemeredi/blob/2a71de73134d10cdfecfe52cec652a386f1aa356/HajnalSzemeredi/Defs.lean#L148-L151

module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_7e.hex_65.Def_HajnalSzemeredi_Defs
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Classical Finset
open HajnalSzemeredi
variable {V : Type*} (G : SimpleGraph V)
variable {G}
variable {S : Finset V} {c : V → ℕ} {v : V} {j : ℕ}

theorem HajnalSzemeredi.card_cls_update_old (hv : v ∈ S) (hj : c v ≠ j) :
    (cls S (Function.update c v j) (c v)).card + 1 = (cls S c (c v)).card := by sorry
