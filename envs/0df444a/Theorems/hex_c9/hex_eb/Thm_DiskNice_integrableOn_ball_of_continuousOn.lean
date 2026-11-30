-- Prove2me | Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
-- name    : DiskNice.integrableOn_ball_of_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:20:52.182181+00:00
-- url     : https://prove2.me/theorems/c9eb5c0d-bb55-5d1a-b067-131a0253244f
-- title:
--   Disk Nice: integrable On ball of continuous On
-- statement:
--   The Disk Nice construction uses the integrable On ball of continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8133-L8135
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8133-L8135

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

theorem DiskNice.integrableOn_ball_of_continuousOn {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) := by sorry
