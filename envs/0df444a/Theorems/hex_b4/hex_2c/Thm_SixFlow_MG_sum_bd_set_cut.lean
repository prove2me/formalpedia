-- Prove2me | Theorems.hex_b4.hex_2c.Thm_SixFlow_MG_sum_bd_set_cut
-- name    : SixFlow.MG.sum_bd_set_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:22.184193+00:00
-- url     : https://prove2.me/theorems/b42cdeb5-2404-5cf6-b3ab-29e6b31c4416
-- title:
--   MG: sum bd set cut
-- statement:
--   The net inflow into a set only involves the crossing edges.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L150-L155
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L150-L155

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

theorem SixFlow.MG.sum_bd_set_cut (f : E → A) (S : Finset V) :
    ∑ v ∈ S, M.bd f v =
      ∑ e ∈ M.cut S, ((if M.tgt e ∈ S then f e else 0) - (if M.src e ∈ S then f e else 0)) := by sorry
