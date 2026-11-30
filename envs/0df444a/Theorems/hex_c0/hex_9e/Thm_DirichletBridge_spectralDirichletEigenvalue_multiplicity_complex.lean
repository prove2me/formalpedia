-- Prove2me | Theorems.hex_c0.hex_9e.Thm_DirichletBridge_spectralDirichletEigenvalue_multiplicity_complex
-- name    : DirichletBridge.spectralDirichletEigenvalue_multiplicity_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:53.200156+00:00
-- url     : https://prove2.me/theorems/c09e9ff8-7780-5971-844e-fe4e3478ecd0
-- title:
--   Dirichlet Bridge: spectral Dirichlet Eigenvalue multiplicity complex
-- statement:
--   Complex multiplicity equals the number of occurrences in the very same
--   ordered list. No doubling of multiplicities occurs.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8566-L8576
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8566-L8576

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

theorem DirichletBridge.spectralDirichletEigenvalue_multiplicity_complex (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    Set.ncard {j : ℕ | 0 < j ∧ spectralDirichletEigenvalue Ω hbdd j = lam} =
      Module.finrank ℂ
        (PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) := by sorry
