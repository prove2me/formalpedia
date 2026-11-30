-- Prove2me | Theorems.hex_6f.hex_77.Thm_DirichletBridge_complexify_hasEigenvalue_iff
-- name    : DirichletBridge.complexify_hasEigenvalue_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:37.717083+00:00
-- url     : https://prove2.me/theorems/6f777670-61d7-5581-8470-fbaa73dffa0c
-- title:
--   Dirichlet Bridge: complexify has Eigenvalue iff
-- statement:
--   The Dirichlet Bridge construction uses the complexify has Eigenvalue iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7076-L7104
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7076-L7104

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

theorem DirichletBridge.complexify_hasEigenvalue_iff (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ) :
    Module.End.HasEigenvalue (complexify Ω T).toLinearMap (μ : ℂ) ↔
      Module.End.HasEigenvalue T.toLinearMap μ := by sorry
