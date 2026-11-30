-- Prove2me | Theorems.hex_4d.hex_98.Thm_norm_helmDiv_le
-- name    : norm_helmDiv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:34.685641+00:00
-- url     : https://prove2.me/theorems/4d98111e-3fad-5273-a7c8-540b5babb3d2
-- title:
--   norm helm Div le: norm helm Div le
-- statement:
--   The norm helm Div le construction uses the norm helm Div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4037-L4087
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4037-L4087

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_helmDiv_le {k : ℝ} (hk : 0 < k) (F : 𝓢(ℂ, ℂ))
    (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → F ξ = 0) :
    ∃ C, ∀ ξ, ‖helmDiv k F ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-5 : ℝ) := by sorry
