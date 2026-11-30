-- Prove2me | Theorems.hex_56.hex_9a.Thm_DirichletBridge_finrank_complexified_eigenspace
-- name    : DirichletBridge.finrank_complexified_eigenspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:43.048181+00:00
-- url     : https://prove2.me/theorems/569adf67-e595-55b7-a794-100d04981eb0
-- title:
--   Dirichlet Bridge: finrank complexified eigenspace
-- statement:
--   This is complex multiplicity, not the twice-as-large underlying real dimension.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7133-L7149
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7133-L7149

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

theorem DirichletBridge.finrank_complexified_eigenspace (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ)
    [Module.Finite ℝ (Module.End.eigenspace T.toLinearMap μ)] :
    Module.finrank ℂ (Module.End.eigenspace (complexify Ω T).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by sorry
