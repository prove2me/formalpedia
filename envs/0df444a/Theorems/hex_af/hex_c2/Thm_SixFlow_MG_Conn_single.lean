-- Prove2me | Theorems.hex_af.hex_c2.Thm_SixFlow_MG_Conn_single
-- name    : SixFlow.MG.Conn.single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:47.727069+00:00
-- url     : https://prove2.me/theorems/afc2dd9a-3bc3-5560-aa71-7bf659d0ab98
-- title:
--   Conn: single
-- statement:
--   The Conn construction uses the single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L253-L265
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L253-L265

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

theorem SixFlow.MG.Conn.single {e : E} (he : e ∈ M.act) : M.Conn {e} {M.src e, M.tgt e} := by sorry
