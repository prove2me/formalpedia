-- Prove2me | Theorems.hex_89.hex_ef.Thm_SixFlow_MG_bd_add
-- name    : SixFlow.MG.bd_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:57.534695+00:00
-- url     : https://prove2.me/theorems/89efc472-1746-5051-b9bd-6551b0454c72
-- title:
--   MG: bd add
-- statement:
--   The MG construction uses the bd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L99-L103
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L99-L103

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

theorem SixFlow.MG.bd_add (f g : E → A) : M.bd (f + g) = M.bd f + M.bd g := by sorry
