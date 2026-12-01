-- Prove2me | Theorems.hex_d5.hex_44.Thm_P2M_SixFlow_MG_bd_add__b082594e4ee6
-- name    : P2M_SixFlow_MG_bd_add__b082594e4ee6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:07.231198+00:00
-- url     : https://prove2.me/theorems/d544fb21-a4eb-55d6-8429-87236974153f
-- title:
--   P2 M Six Flow MG bd add  b082594e4ee6: P2 M Six Flow MG bd add  b082594e4ee6
-- statement:
--   The P2 M Six Flow MG bd add  b082594e4ee6 construction uses the P2 M Six Flow MG bd add  b082594e4ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L105-L105
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L105-L105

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

theorem P2M_SixFlow_MG_bd_add__b082594e4ee6 (f g : E → A) : M.bd (fun e => f e + g e) = M.bd f + M.bd g := by sorry

alias «SixFlow».«MG».«bd_add'» := P2M_SixFlow_MG_bd_add__b082594e4ee6
