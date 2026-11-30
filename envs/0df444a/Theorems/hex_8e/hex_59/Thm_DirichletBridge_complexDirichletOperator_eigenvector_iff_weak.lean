-- Prove2me | Theorems.hex_8e.hex_59.Thm_DirichletBridge_complexDirichletOperator_eigenvector_iff_weak
-- name    : DirichletBridge.complexDirichletOperator_eigenvector_iff_weak
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:38.072113+00:00
-- url     : https://prove2.me/theorems/8e598430-79c4-5e2e-a639-c3a838c94f97
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator eigenvector iff weak
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Operator eigenvector iff weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8335-L8343
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8335-L8343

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

theorem DirichletBridge.complexDirichletOperator_eigenvector_iff_weak (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (lam : ℂ) :
    (∃ hu : complexInclusion Ω u ∈ (complexDirichletOperator Ω hbdd).domain,
      complexDirichletOperator Ω hbdd ⟨complexInclusion Ω u, hu⟩ =
        lam • complexInclusion Ω u) ↔
      ∀ v : ComplexH01 Ω, complexEnergyForm Ω u v =
        star lam * ⟪complexInclusion Ω u, complexInclusion Ω v⟫_ℂ := by sorry
