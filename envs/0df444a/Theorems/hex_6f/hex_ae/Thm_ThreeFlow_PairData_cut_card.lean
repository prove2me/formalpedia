-- Prove2me | Theorems.hex_6f.hex_ae.Thm_ThreeFlow_PairData_cut_card
-- name    : ThreeFlow.PairData.cut_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:23:04.717155+00:00
-- url     : https://prove2.me/theorems/6faef724-c632-5e33-ad72-c15dea17531d
-- title:
--   Pair Data: cut card
-- statement:
--   Cut sizes after lifting a pair: a set avoiding `u` loses two edges iff it contains both
--   `a` and `b`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L142-L146
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L142-L146

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.PairData.cut_card (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A) :
    ((liftPair M u p q b).cut A).card + (if a ∈ A ∧ b ∈ A then 2 else 0) = (M.cut A).card := by sorry
