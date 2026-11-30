-- Prove2me | Theorems.hex_84.hex_30.Thm_continuousOn_holVec
-- name    : continuousOn_holVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:59.708103+00:00
-- url     : https://prove2.me/theorems/84302f0a-25d1-5181-ae70-d41db077098d
-- title:
--   continuous On hol Vec: continuous On hol Vec
-- statement:
--   The continuous On hol Vec construction uses the continuous On hol Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L982-L987
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L982-L987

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

theorem continuousOn_holVec (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : ContinuousOn (holVec G k r) (Icc 0 (2 * π)) := by sorry
