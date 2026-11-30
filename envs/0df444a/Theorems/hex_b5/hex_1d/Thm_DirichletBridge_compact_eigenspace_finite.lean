-- Prove2me | Theorems.hex_b5.hex_1d.Thm_DirichletBridge_compact_eigenspace_finite
-- name    : DirichletBridge.compact_eigenspace_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:44.298741+00:00
-- url     : https://prove2.me/theorems/b51de8e7-23cf-5012-8407-36a65e9d8ee1
-- title:
--   Dirichlet Bridge: compact eigenspace finite
-- statement:
--   A nonzero eigenspace of an actual compact operator is finite dimensional.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7152-L7179
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7152-L7179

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

theorem DirichletBridge.compact_eigenspace_finite {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (μ : ℝ) (hμ : μ ≠ 0) : Module.Finite ℝ (Module.End.eigenspace T.toLinearMap μ) := by sorry
