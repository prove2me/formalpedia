-- Prove2me | Theorems.hex_68.hex_96.Thm_DirichletBridge_complexify_hasEigenvalue_real
-- name    : DirichletBridge.complexify_hasEigenvalue_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:40.504246+00:00
-- url     : https://prove2.me/theorems/6896d611-aa3f-5443-893d-4886fae1ebe1
-- title:
--   Dirichlet Bridge: complexify has Eigenvalue real
-- statement:
--   The Dirichlet Bridge construction uses the complexify has Eigenvalue real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7106-L7111
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7106-L7111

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

theorem DirichletBridge.complexify_hasEigenvalue_real (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (hT : T.IsSymmetric)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (complexify Ω T).toLinearMap μ) :
    (μ.re : ℂ) = μ := by sorry
