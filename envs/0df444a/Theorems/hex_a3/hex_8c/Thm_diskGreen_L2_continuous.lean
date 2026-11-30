-- Prove2me | Theorems.hex_a3.hex_8c.Thm_diskGreen_L2_continuous
-- name    : diskGreen_L2_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:32.48888+00:00
-- url     : https://prove2.me/theorems/a38c9c06-dbd9-55d2-978c-623439c4045e
-- title:
--   disk Green L2 continuous: disk Green L2 continuous
-- statement:
--   **`L²` continuity of the Green function.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7045-L7120
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7045-L7120

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem diskGreen_L2_continuous {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - w₀‖ < δ →
      ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2 ≤ ε := by sorry
