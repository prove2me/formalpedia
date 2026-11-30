-- Prove2me | Theorems.hex_b8.hex_a5.Thm_abs_setIntegral_le_layer
-- name    : abs_setIntegral_le_layer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:09.664738+00:00
-- url     : https://prove2.me/theorems/b8a53afd-72ef-524c-b7ac-dde138e01c1f
-- title:
--   abs set Integral le layer: abs set Integral le layer
-- statement:
--   The abs set Integral le layer construction uses the abs set Integral le layer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7601-L7625
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7601-L7625

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem abs_setIntegral_le_layer {g : ℂ → ℝ} {K t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hK : 0 ≤ K) (hgi : IntegrableOn g (ball 0 1)) (hg : ∀ z ∈ ball (0 : ℂ) 1, |g z| ≤ K)
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, z ∉ annLayer t → g z = 0) :
    |∫ z in ball (0 : ℂ) 1, g z| ≤ K * (2 * π * t) := by sorry
