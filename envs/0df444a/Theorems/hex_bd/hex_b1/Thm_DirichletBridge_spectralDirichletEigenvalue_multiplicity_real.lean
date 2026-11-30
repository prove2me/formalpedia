-- Prove2me | Theorems.hex_bd.hex_b1.Thm_DirichletBridge_spectralDirichletEigenvalue_multiplicity_real
-- name    : DirichletBridge.spectralDirichletEigenvalue_multiplicity_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:06.507601+00:00
-- url     : https://prove2.me/theorems/bdb157db-0e10-5d5a-bc92-66b330bb256d
-- title:
--   Dirichlet Bridge: spectral Dirichlet Eigenvalue multiplicity real
-- statement:
--   The numbered spectral values repeat exactly as often as the dimension of the
--   actual real Dirichlet eigenspace.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8541-L8562
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8541-L8562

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

theorem DirichletBridge.spectralDirichletEigenvalue_multiplicity_real (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    Set.ncard {j : ℕ | 0 < j ∧ spectralDirichletEigenvalue Ω hbdd j = lam} =
      Module.finrank ℝ (PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) := by sorry
