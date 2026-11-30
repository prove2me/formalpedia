-- Prove2me | Theorems.hex_8c.hex_eb.Thm_norm_conj_projE0_le
-- name    : norm_conj_projE0_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:19.316908+00:00
-- url     : https://prove2.me/theorems/8cebd3e1-2efb-535a-8158-71fda026b438
-- title:
--   norm conj proj E0 le: norm conj proj E0 le
-- statement:
--   Bounds for the rank-one operators `W^* P₀ W`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1434-L1457
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1434-L1457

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

theorem norm_conj_projE0_le {W V : L2N →L[ℂ] L2N} (hW : W ∈ unitary (L2N →L[ℂ] L2N))
    (hV : V ∈ unitary (L2N →L[ℂ] L2N)) :
    ‖star W * projE0 * W‖ ≤ 1 ∧
      ‖star W * projE0 * W - star V * projE0 * V‖ ≤ 2 * ‖W - V‖ := by sorry
