-- Prove2me | Theorems.hex_d6.hex_6a.Thm_continuousOn_holA
-- name    : continuousOn_holA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:08.99131+00:00
-- url     : https://prove2.me/theorems/d66a604c-4fc0-5e2b-8bb1-ee71b7947075
-- title:
--   continuous On hol A: continuous On hol A
-- statement:
--   Continuity of `r ↦ A_r` in operator norm on `[0, 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L834-L843
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L834-L843

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_holA (hG : DifferentiableOn ℂ G (ball 0 1)) :
    ContinuousOn (holA G k) (Ico 0 1) := by sorry
