-- Prove2me | Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins
-- name    : SixFlow.MG.mem_ins
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:58.410619+00:00
-- url     : https://prove2.me/theorems/872182f4-dc37-536d-ab5b-294507922660
-- title:
--   MG: mem ins
-- statement:
--   The MG construction uses the mem ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L69-L70
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L69-L70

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

theorem SixFlow.MG.mem_ins {T : Finset V} {e : E} : e ∈ M.ins T ↔ e ∈ M.act ∧ M.src e ∈ T ∧ M.tgt e ∈ T := by sorry
