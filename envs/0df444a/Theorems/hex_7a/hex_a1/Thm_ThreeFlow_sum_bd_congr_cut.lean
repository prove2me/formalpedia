-- Prove2me | Theorems.hex_7a.hex_a1.Thm_ThreeFlow_sum_bd_congr_cut
-- name    : ThreeFlow.sum_bd_congr_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:23.821038+00:00
-- url     : https://prove2.me/theorems/7aa19462-ee7a-5896-9706-394bde25c92a
-- title:
--   Three Flow: sum bd congr cut
-- statement:
--   The Three Flow construction uses the sum bd congr cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L32-L35
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L32-L35

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.sum_bd_congr_cut (M : MG V E) {f g : E → ZMod 3} {A : Finset V}
    (h : ∀ e ∈ M.cut A, f e = g e) : ∑ v ∈ A, M.bd f v = ∑ v ∈ A, M.bd g v := by sorry
