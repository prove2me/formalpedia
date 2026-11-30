-- Prove2me | Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
-- name    : continuousOn_holW
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:56:58.150139+00:00
-- url     : https://prove2.me/theorems/8d0fd217-02b2-43fd-b9c1-65237b59abf0
-- title:
--   continuous On hol W: continuous On hol W
-- statement:
--   The continuous On hol W construction uses the continuous On hol W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1194-L1196
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1194-L1196

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_holW (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : ContinuousOn (holW G k r) (Icc 0 (2 * π)) := by sorry
