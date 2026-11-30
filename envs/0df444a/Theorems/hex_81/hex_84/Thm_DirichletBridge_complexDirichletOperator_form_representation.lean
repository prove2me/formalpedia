-- Prove2me | Theorems.hex_81.hex_84.Thm_DirichletBridge_complexDirichletOperator_form_representation
-- name    : DirichletBridge.complexDirichletOperator_form_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:13:22.866284+00:00
-- url     : https://prove2.me/theorems/81843541-f03d-5a4e-9096-7655edb8f651
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator form representation
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Operator form representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8277-L8303
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8277-L8303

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

theorem DirichletBridge.complexDirichletOperator_form_representation (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∃ hu : complexInclusion Ω u ∈ (complexDirichletOperator Ω hbdd).domain,
      complexDirichletOperator Ω hbdd ⟨complexInclusion Ω u, hu⟩ = f) ↔
      ∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ := by sorry
