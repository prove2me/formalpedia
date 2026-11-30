-- Prove2me | Theorems.hex_b2.hex_87.Thm_DirichletBridge_complex_form_equation_iff_real
-- name    : DirichletBridge.complex_form_equation_iff_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:11:27.32927+00:00
-- url     : https://prove2.me/theorems/b287c45b-d8e0-50ce-b16f-d962b4b18c48
-- title:
--   Dirichlet Bridge: complex form equation iff real
-- statement:
--   The native complex weak equation is exactly its two real component
--   equations, with the usual sum of the two coordinate derivative energies.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7555-L7577
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7555-L7577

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

theorem DirichletBridge.complex_form_equation_iff_real (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ) ↔
      (∀ v : H01 Ω, energyForm Ω (realH01Part Ω hΩ u) v =
        ⟪reL2 Ω f, inclusion Ω v⟫_ℝ) ∧
      (∀ v : H01 Ω, energyForm Ω (imagH01Part Ω hΩ u) v =
        ⟪imL2 Ω f, inclusion Ω v⟫_ℝ) := by sorry
