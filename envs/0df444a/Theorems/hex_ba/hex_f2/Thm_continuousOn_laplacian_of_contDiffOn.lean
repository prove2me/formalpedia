-- Prove2me | Theorems.hex_ba.hex_f2.Thm_continuousOn_laplacian_of_contDiffOn
-- name    : continuousOn_laplacian_of_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:18:45.786155+00:00
-- url     : https://prove2.me/theorems/baf2db19-a82e-5d71-8ed2-f7d4a3aaa25a
-- title:
--   continuous On laplacian of cont Diff On: continuous On laplacian of cont Diff On
-- statement:
--   The continuous On laplacian of cont Diff On construction uses the continuous On laplacian of cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7766-L7775
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7766-L7775

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem continuousOn_laplacian_of_contDiffOn {f : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) : ContinuousOn (Laplacian.laplacian f) O := by sorry
