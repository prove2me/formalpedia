-- Prove2me | Theorems.hex_83.hex_39.Thm_coefOf_smul
-- name    : coefOf_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:06.57015+00:00
-- url     : https://prove2.me/theorems/8339ec8c-4997-5e27-8cee-637d14d19779
-- title:
--   coef Of smul: coef Of smul
-- statement:
--   The coef Of smul construction uses the coef Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L359-L360
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L359-L360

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

theorem coefOf_smul (a : ℝ) (d : ℂ) : coefOf k ((a : ℂ) * d) = (a : ℂ) • coefOf k d := by sorry
