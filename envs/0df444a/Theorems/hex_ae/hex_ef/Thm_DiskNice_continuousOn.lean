-- Prove2me | Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
-- name    : DiskNice.continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:38:33.462312+00:00
-- url     : https://prove2.me/theorems/aeef205c-bc5c-5f52-9a89-e5e71d96c467
-- title:
--   Disk Nice: continuous On
-- statement:
--   The Disk Nice construction uses the continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8096-L8098
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8096-L8098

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

theorem DiskNice.continuousOn (hw : DiskNice w) : ContinuousOn w (closedBall 0 1) := by sorry
