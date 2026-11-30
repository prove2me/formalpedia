-- Prove2me | Theorems.hex_70.hex_2c.Thm_continuousOn_dMix_uncurry
-- name    : continuousOn_dMix_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:33.80655+00:00
-- url     : https://prove2.me/theorems/702c46ed-cccc-5a92-898b-95e2fb752799
-- title:
--   continuous On d Mix uncurry: continuous On d Mix uncurry
-- statement:
--   The continuous On d Mix uncurry construction uses the continuous On d Mix uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L457-L473
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L457-L473

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_dMix_uncurry (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (dMix G)) (Icc 0 b ×ˢ univ) := by sorry
