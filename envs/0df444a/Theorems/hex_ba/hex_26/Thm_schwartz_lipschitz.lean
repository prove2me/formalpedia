-- Prove2me | Theorems.hex_ba.hex_26.Thm_schwartz_lipschitz
-- name    : schwartz_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:15.427462+00:00
-- url     : https://prove2.me/theorems/ba26a1e0-e8a5-556e-8a70-4962d2f265c7
-- title:
--   schwartz lipschitz: schwartz lipschitz
-- statement:
--   The schwartz lipschitz construction uses the schwartz lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3963-L3970
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3963-L3970

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem schwartz_lipschitz (F : 𝓢(ℂ, ℂ)) : ∃ L, 0 ≤ L ∧ ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖ := by sorry
