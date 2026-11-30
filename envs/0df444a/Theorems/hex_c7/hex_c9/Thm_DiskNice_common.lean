-- Prove2me | Theorems.hex_c7.hex_c9.Thm_DiskNice_common
-- name    : DiskNice.common
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:41.024616+00:00
-- url     : https://prove2.me/theorems/c7c9923f-f5de-5acc-ae83-56da3c243108
-- title:
--   Disk Nice: common
-- statement:
--   The Disk Nice construction uses the common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8080-L8085
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8080-L8085

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}

theorem DiskNice.common (hw : DiskNice w) (hv : DiskNice v) :
    ∃ O : Set ℂ, IsOpen O ∧ closedBall (0 : ℂ) 1 ⊆ O ∧ ContDiffOn ℝ 2 w O ∧ ContDiffOn ℝ 2 v O := by sorry
