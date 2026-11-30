-- Prove2me | Theorems.hex_7d.hex_a2.Thm_DiskNice_fderiv_continuousOn
-- name    : DiskNice.fderiv_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:22.807922+00:00
-- url     : https://prove2.me/theorems/7da25a5e-0912-59fa-ad70-71a028c9f863
-- title:
--   Disk Nice: fderiv continuous On
-- statement:
--   The Disk Nice construction uses the fderiv continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8105-L8108
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8105-L8108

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

theorem DiskNice.fderiv_continuousOn (hw : DiskNice w) :
    ContinuousOn (fderiv ℝ w) (closedBall 0 1) := by sorry
