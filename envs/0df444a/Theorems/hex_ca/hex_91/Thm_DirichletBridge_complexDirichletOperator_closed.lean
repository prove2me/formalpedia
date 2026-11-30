-- Prove2me | Theorems.hex_ca.hex_91.Thm_DirichletBridge_complexDirichletOperator_closed
-- name    : DirichletBridge.complexDirichletOperator_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:18.42874+00:00
-- url     : https://prove2.me/theorems/ca91e4e8-789e-5bf9-9869-0e459cc2059b
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator closed
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Operator closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8266-L8268
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8266-L8268

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace

theorem DirichletBridge.complexDirichletOperator_closed (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : (complexDirichletOperator Ω hbdd).IsClosed := by sorry
