-- Prove2me | Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
-- name    : DiskNice.contDiffAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:56:20.214136+00:00
-- url     : https://prove2.me/theorems/6cd6f830-cbb3-5cbf-a636-fddb79c8e071
-- title:
--   Disk Nice: cont Diff At
-- statement:
--   The Disk Nice construction uses the cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8110-L8113
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8110-L8113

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

theorem DiskNice.contDiffAt (hw : DiskNice w) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ContDiffAt ℝ 2 w z := by sorry
