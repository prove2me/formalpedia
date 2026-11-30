-- Prove2me | Theorems.hex_6e.hex_29.Thm_DirichletBridge_dirichletEigenvalue_eq_spectral
-- name    : DirichletBridge.dirichletEigenvalue_eq_spectral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:37.42018+00:00
-- url     : https://prove2.me/theorems/6e297fc9-1cbf-5217-bb3c-3924c985e2cc
-- title:
--   Dirichlet Bridge: dirichlet Eigenvalue eq spectral
-- statement:
--   The missing identification between the original smooth-core min-max
--   and the ordered spectrum of the genuine Dirichlet operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6487-L6497
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6487-L6497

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace

theorem DirichletBridge.dirichletEigenvalue_eq_spectral (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    dirichletEigenvalue Ω j = ENNReal.ofReal (spectralDirichletEigenvalue Ω hbdd j) := by sorry
