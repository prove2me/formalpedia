-- Prove2me | Theorems.hex_d1.hex_00.Thm_continuousOn_holM
-- name    : continuousOn_holM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:21.748082+00:00
-- url     : https://prove2.me/theorems/d10034e7-4403-5d14-b604-83df1a99ec52
-- title:
--   continuous On hol M: continuous On hol M
-- statement:
--   The continuous On hol M construction uses the continuous On hol M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1098-L1104
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1098-L1104

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_holM (hG : DifferentiableOn ℂ G (ball 0 1)) :
    ContinuousOn (fun r => holH G k r * star (holR G k r)) (Ico 0 1) := by sorry
