-- Prove2me | Theorems.hex_9f.hex_78.Thm_SixFlow_MG_Conn_route
-- name    : SixFlow.MG.Conn.route
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:59:12.244478+00:00
-- url     : https://prove2.me/theorems/9f7842a9-aa43-5cc7-88b1-8bba20a7a1cb
-- title:
--   Conn: route
-- statement:
--   **Routing.** If `Q` connects `W`, every demand on `W` with total zero is the net inflow of a
--   function supported on `Q`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L302-L336
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L302-L336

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

theorem SixFlow.MG.Conn.route {Q : Finset E} {W : Finset V} (hC : M.Conn Q W) (β : V → A)
    (hβ : ∀ v, v ∉ W → β v = 0) (hsum : ∑ v, β v = 0) :
    ∃ h : E → A, (∀ e, e ∉ Q → h e = 0) ∧ M.bd h = β := by sorry
