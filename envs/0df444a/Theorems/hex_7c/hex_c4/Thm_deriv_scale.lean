-- Prove2me | Theorems.hex_7c.hex_c4.Thm_deriv_scale
-- name    : deriv_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:50.30354+00:00
-- url     : https://prove2.me/theorems/7cc4c5cb-66c2-4a38-a3bf-acb37ba95a37
-- title:
--   deriv scale: deriv scale
-- statement:
--   The deriv scale construction uses the deriv scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3511-L3514
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3511-L3514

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

theorem deriv_scale (s : ℝ) (w : ℂ) :
    deriv (fun z => G ((s : ℂ) * z)) w = (s : ℂ) * deriv G ((s : ℂ) * w) := by sorry
