-- Prove2me | Theorems.hex_6a.hex_55.Thm_coefAng_scale
-- name    : coefAng_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:48:53.575621+00:00
-- url     : https://prove2.me/theorems/6a55b496-8728-5006-b057-197c0d92568c
-- title:
--   coef Ang scale: coef Ang scale
-- statement:
--   The coef Ang scale construction uses the coef Ang scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3521-L3524
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3521-L3524

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem coefAng_scale (s r : ℝ) :
    coefAng (fun z => G ((s : ℂ) * z)) k r = coefAng G k (s * r) := by sorry
