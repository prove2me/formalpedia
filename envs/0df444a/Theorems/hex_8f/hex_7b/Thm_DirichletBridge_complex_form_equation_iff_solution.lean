-- Prove2me | Theorems.hex_8f.hex_7b.Thm_DirichletBridge_complex_form_equation_iff_solution
-- name    : DirichletBridge.complex_form_equation_iff_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:07.025114+00:00
-- url     : https://prove2.me/theorems/8f7b32a3-99c3-5b77-86be-1ddd0bfac544
-- title:
--   Dirichlet Bridge: complex form equation iff solution
-- statement:
--   The Dirichlet Bridge construction uses the complex form equation iff solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7604-L7619
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7604-L7619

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complex_form_equation_iff_solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ) ↔
      u = complexFormSolution Ω hbdd f := by sorry
