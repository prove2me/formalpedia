-- Prove2me | Theorems.hex_59.hex_87.Thm_helmSymb_mul_helmDiv
-- name    : helmSymb_mul_helmDiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:12.214267+00:00
-- url     : https://prove2.me/theorems/5987c826-2457-5fd3-8516-b1ddd5ec7e5b
-- title:
--   helm Symb mul helm Div: helm Symb mul helm Div
-- statement:
--   The helm Symb mul helm Div construction uses the helm Symb mul helm Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3948-L3961
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3948-L3961

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmSymb_mul_helmDiv {k : ℝ} (hk : 0 < k) {F : ℂ → ℂ}
    (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → F ξ = 0) (ξ : ℂ) :
    (helmSymb k ξ : ℂ) * helmDiv k F ξ = F ξ := by sorry
