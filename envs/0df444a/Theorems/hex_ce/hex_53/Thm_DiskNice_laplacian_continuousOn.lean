-- Prove2me | Theorems.hex_ce.hex_53.Thm_DiskNice_laplacian_continuousOn
-- name    : DiskNice.laplacian_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:42.281354+00:00
-- url     : https://prove2.me/theorems/ce53c8c7-3c52-5dcc-b84c-9545981870e0
-- title:
--   Disk Nice: laplacian continuous On
-- statement:
--   The Disk Nice construction uses the laplacian continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8100-L8103
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8100-L8103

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

theorem DiskNice.laplacian_continuousOn (hw : DiskNice w) :
    ContinuousOn (Laplacian.laplacian w) (closedBall 0 1) := by sorry
