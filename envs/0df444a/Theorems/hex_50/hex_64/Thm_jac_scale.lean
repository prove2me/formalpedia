-- Prove2me | Theorems.hex_50.hex_64.Thm_jac_scale
-- name    : jac_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:49:45.770861+00:00
-- url     : https://prove2.me/theorems/50644013-21e7-5b8e-9129-ab5b7bda70ed
-- title:
--   jac scale: jac scale
-- statement:
--   The jac scale construction uses the jac scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3529-L3533
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3529-L3533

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

theorem jac_scale {s : ℝ} (hs : 0 ≤ s) (r θ : ℝ) :
    jac (fun z => G ((s : ℂ) * z)) r θ = s * jac G (s * r) θ := by sorry
