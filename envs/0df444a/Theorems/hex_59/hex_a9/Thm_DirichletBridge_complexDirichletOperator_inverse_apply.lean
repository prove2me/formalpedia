-- Prove2me | Theorems.hex_59.hex_a9.Thm_DirichletBridge_complexDirichletOperator_inverse_apply
-- name    : DirichletBridge.complexDirichletOperator_inverse_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:03.794848+00:00
-- url     : https://prove2.me/theorems/59a98b00-289a-5125-ba5e-6eec06fbb1a8
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator inverse apply
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Operator inverse apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8270-L8275
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8270-L8275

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

theorem DirichletBridge.complexDirichletOperator_inverse_apply (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : (complexDirichletOperator Ω hbdd).domain) :
    complexDirichletResolventZero Ω hbdd (complexDirichletOperator Ω hbdd u) =
      (u : ComplexDomainL2 Ω) := by sorry
