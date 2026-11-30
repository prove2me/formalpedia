-- Prove2me | Theorems.hex_bc.hex_91.Thm_memLp_of_continuousOn_closedBall
-- name    : memLp_of_continuousOn_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:31.968229+00:00
-- url     : https://prove2.me/theorems/bc91072e-f012-578d-a1a3-9ae18783da0c
-- title:
--   mem Lp of continuous On closed Ball: mem Lp of continuous On closed Ball
-- statement:
--   The mem Lp of continuous On closed Ball construction uses the mem Lp of continuous On closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L114-L120
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L114-L120

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem memLp_of_continuousOn_closedBall {φ : ℂ → ℝ} (hφ : ContinuousOn φ (closedBall 0 1)) :
    MemLp φ 2 (volume.restrict (ball (0 : ℂ) 1)) := by sorry
