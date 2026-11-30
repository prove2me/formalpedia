-- Prove2me | Theorems.hex_8d.hex_7d.Thm_DirichletBridge_complexDirichletResolventZero_hasEigenvalue_iff
-- name    : DirichletBridge.complexDirichletResolventZero_hasEigenvalue_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:41:03.358213+00:00
-- url     : https://prove2.me/theorems/8d7d7fb6-4ca0-576e-8457-ef0e4b1e6f7f
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero has Eigenvalue iff
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero has Eigenvalue iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7231-L7235
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7231-L7235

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexDirichletResolventZero_hasEigenvalue_iff (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) :
    Module.End.HasEigenvalue (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ) ↔
      Module.End.HasEigenvalue (dirichletResolventZero Ω hbdd).toLinearMap μ := by sorry
