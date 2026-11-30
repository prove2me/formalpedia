-- Prove2me | Theorems.hex_98.hex_a7.Thm_DirichletBridge_complexDirichletOperator_domain_iff
-- name    : DirichletBridge.complexDirichletOperator_domain_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:18.410277+00:00
-- url     : https://prove2.me/theorems/98a7e572-02ca-508f-96c5-093129b5f0c1
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator domain iff
-- statement:
--   The operator domain consists precisely of H₀¹ functions whose weak
--   Dirichlet Laplacian is represented by an L² function.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8307-L8322
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8307-L8322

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

theorem DirichletBridge.complexDirichletOperator_domain_iff (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (f : ComplexDomainL2 Ω) :
    f ∈ (complexDirichletOperator Ω hbdd).domain ↔
      ∃ u : ComplexH01 Ω, complexInclusion Ω u = f ∧
        ∃ g : ComplexDomainL2 Ω, ∀ v : ComplexH01 Ω,
          complexEnergyForm Ω u v = ⟪g, complexInclusion Ω v⟫_ℂ := by sorry
