-- Prove2me | Theorems.hex_6b.hex_5f.Thm_continuousOn_coefAng_uncurry
-- name    : continuousOn_coefAng_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:23:21.232162+00:00
-- url     : https://prove2.me/theorems/6b5fa6dd-983d-5495-9b77-961702b03871
-- title:
--   continuous On coef Ang uncurry: continuous On coef Ang uncurry
-- statement:
--   The continuous On coef Ang uncurry construction uses the continuous On coef Ang uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1484-L1491
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1484-L1491

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_coefAng_uncurry (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (coefAng G k)) (Icc 0 b ×ˢ univ) := by sorry
