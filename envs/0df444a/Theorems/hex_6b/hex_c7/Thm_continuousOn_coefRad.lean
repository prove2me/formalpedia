-- Prove2me | Theorems.hex_6b.hex_c7.Thm_continuousOn_coefRad
-- name    : continuousOn_coefRad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:50:06.821343+00:00
-- url     : https://prove2.me/theorems/6bc7ceba-e110-510f-a20a-1123b19a9eed
-- title:
--   continuous On coef Rad: continuous On coef Rad
-- statement:
--   The continuous On coef Rad construction uses the continuous On coef Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L788-L798
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L788-L798

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}

theorem continuousOn_coefRad {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) : ContinuousOn (coefRad F k) (Ico 0 1) := by sorry
