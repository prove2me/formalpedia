-- Prove2me | Theorems.hex_96.hex_4e.Thm_DirichletBridge_complex_Dirichlet_eigenvalue_iff_indexed
-- name    : DirichletBridge.complex_Dirichlet_eigenvalue_iff_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:46:35.932873+00:00
-- url     : https://prove2.me/theorems/964ebbde-ba89-4c79-9f07-730ddee8780a
-- title:
--   Dirichlet Bridge: complex Dirichlet eigenvalue iff indexed
-- statement:
--   The list exhausts the positive complex Dirichlet eigenvalues, and every
--   listed value is an eigenvalue of the actual complex partial operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8531-L8537
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8531-L8537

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
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace

theorem DirichletBridge.complex_Dirichlet_eigenvalue_iff_indexed (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    (∃ x : ComplexDomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) ↔
      ∃ j : ℕ, 1 ≤ j ∧ spectralDirichletEigenvalue Ω hbdd j = lam := by sorry
