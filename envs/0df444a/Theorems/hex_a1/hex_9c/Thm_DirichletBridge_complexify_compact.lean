-- Prove2me | Theorems.hex_a1.hex_9c.Thm_DirichletBridge_complexify_compact
-- name    : DirichletBridge.complexify_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:28.348132+00:00
-- url     : https://prove2.me/theorems/a19c1c54-ea7b-55c9-b5cc-b3a4217f477a
-- title:
--   Dirichlet Bridge: complexify compact
-- statement:
--   The Dirichlet Bridge construction uses the complexify compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6995-L7002
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6995-L7002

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

theorem DirichletBridge.complexify_compact (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (hT : IsCompactOperator T) : IsCompactOperator (complexify Ω T) := by sorry
