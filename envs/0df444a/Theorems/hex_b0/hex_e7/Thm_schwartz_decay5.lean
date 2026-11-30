-- Prove2me | Theorems.hex_b0.hex_e7.Thm_schwartz_decay5
-- name    : schwartz_decay5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:19.43211+00:00
-- url     : https://prove2.me/theorems/b0e7a320-5c7f-5374-a506-f603234ae742
-- title:
--   schwartz decay5: schwartz decay5
-- statement:
--   The schwartz decay5 construction uses the schwartz decay5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3979-L3994
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3979-L3994

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem schwartz_decay5 (F : 𝓢(ℂ, ℂ)) : ∃ D, ∀ ξ, ‖F ξ‖ ≤ D * (1 + ‖ξ‖) ^ (-5 : ℝ) := by sorry
