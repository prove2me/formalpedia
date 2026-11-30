-- Prove2me | Theorems.hex_5d.hex_66.Thm_DirichletBridge_complexDirichletOperator_domain
-- name    : DirichletBridge.complexDirichletOperator_domain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:53.366726+00:00
-- url     : https://prove2.me/theorems/5d66224b-cae7-5d23-9320-ec4227fe0ed5
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator domain
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Operator domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8249-L8251
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8249-L8251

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

theorem DirichletBridge.complexDirichletOperator_domain (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    (complexDirichletOperator Ω hbdd).domain = (complexDirichletResolventZero Ω hbdd).range := by sorry
