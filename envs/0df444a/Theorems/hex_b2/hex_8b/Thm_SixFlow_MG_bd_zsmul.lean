-- Prove2me | Theorems.hex_b2.hex_8b.Thm_SixFlow_MG_bd_zsmul
-- name    : SixFlow.MG.bd_zsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:18.32503+00:00
-- url     : https://prove2.me/theorems/b28ba4bf-db64-5f73-bff5-f314ad283443
-- title:
--   MG: bd zsmul
-- statement:
--   The MG construction uses the bd zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L120-L121
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L120-L121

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

theorem SixFlow.MG.bd_zsmul (h : E → ℤ) (c : A) (v : V) : M.bd (fun e => h e • c) v = M.bd h v • c := by sorry
