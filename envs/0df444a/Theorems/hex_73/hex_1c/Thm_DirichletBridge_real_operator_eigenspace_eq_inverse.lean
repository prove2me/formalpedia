-- Prove2me | Theorems.hex_73.hex_1c.Thm_DirichletBridge_real_operator_eigenspace_eq_inverse
-- name    : DirichletBridge.real_operator_eigenspace_eq_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:05.159226+00:00
-- url     : https://prove2.me/theorems/731c557b-55ac-5642-9f01-2c667533b0f7
-- title:
--   Dirichlet Bridge: real operator eigenspace eq inverse
-- statement:
--   The Dirichlet Bridge construction uses the real operator eigenspace eq inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8426-L8447
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8426-L8447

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

theorem DirichletBridge.real_operator_eigenspace_eq_inverse (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : lam ≠ 0) :
    PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam =
      Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap lam⁻¹ := by sorry
