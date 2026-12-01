-- Prove2me | Theorems.hex_8e.hex_15.Thm_SixFlow_MG_sum_bd_set
-- name    : SixFlow.MG.sum_bd_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:21.168124+00:00
-- url     : https://prove2.me/theorems/8e15c362-9c20-5902-8f3f-a93e4635a8e3
-- title:
--   MG: sum bd set
-- statement:
--   The net inflow into a set is computed from the edges.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L140-L147
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L140-L147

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

theorem SixFlow.MG.sum_bd_set (f : E → A) (S : Finset V) :
    ∑ v ∈ S, M.bd f v =
      ∑ e ∈ M.act, ((if M.tgt e ∈ S then f e else 0) - (if M.src e ∈ S then f e else 0)) := by sorry
