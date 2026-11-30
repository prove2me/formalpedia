-- Prove2me | Theorems.hex_af.hex_b9.Thm_integral_div_cutB
-- name    : integral_div_cutB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:25.163986+00:00
-- url     : https://prove2.me/theorems/afb9f4db-3f7b-4f94-84f6-8e0d13f5aad7
-- title:
--   integral div cut B: integral div cut B
-- statement:
--   **Divergence identity** for a cut-off vector field `(P 1, P I)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7681-L7723
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7681-L7723

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_div_cutB {t : ℝ} (ht : 0 < t) {P : ℂ → ℂ → ℝ}
    (hP : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (P v) z) :
    ∫ z in ball (0 : ℂ) 1, (fderiv ℝ (cutB t) z 1 * P 1 z +
      fderiv ℝ (cutB t) z Complex.I * P Complex.I z +
      cutB t z * (fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I)) = 0 := by sorry
