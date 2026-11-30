-- Prove2me | Theorems.hex_9d.hex_74.Thm_DirichletBridge_dirichletEigenvalue_eq_sobolevEigenvalue
-- name    : DirichletBridge.dirichletEigenvalue_eq_sobolevEigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:17.071879+00:00
-- url     : https://prove2.me/theorems/9d740a09-411d-5d00-a5d2-7b8aa875783c
-- title:
--   Dirichlet Bridge: dirichlet Eigenvalue eq sobolev Eigenvalue
-- statement:
--   The smooth compact-support min-max is the min-max of the genuine H₀¹ form
--   domain. This equality by itself does not yet identify the form values with the
--   operator's ordered spectral eigenvalues.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5593-L5618
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5593-L5618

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
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace

theorem DirichletBridge.dirichletEigenvalue_eq_sobolevEigenvalue (Ω : Set ℂ) {j : ℕ} (hj : 1 ≤ j) :
    dirichletEigenvalue Ω j = sobolevEigenvalue Ω j := by sorry
