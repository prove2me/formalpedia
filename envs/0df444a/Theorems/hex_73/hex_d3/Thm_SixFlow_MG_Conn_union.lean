-- Prove2me | Theorems.hex_73.hex_d3.Thm_SixFlow_MG_Conn_union
-- name    : SixFlow.MG.Conn.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:47.421359+00:00
-- url     : https://prove2.me/theorems/73d3c945-d0a0-515e-a315-ff72d5474b54
-- title:
--   Conn: union
-- statement:
--   The Conn construction uses the union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L241-L251
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L241-L251

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.Conn.union {Q Q' : Finset E} {W W' : Finset V} (h : M.Conn Q W) (h' : M.Conn Q' W')
    {c : V} (hc : c ∈ W) (hc' : c ∈ W') : M.Conn (Q ∪ Q') (W ∪ W') := by sorry
