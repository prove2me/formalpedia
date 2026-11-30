-- Prove2me | Theorems.hex_9a.hex_fa.Thm_norm_apply_sq_le_of_psd
-- name    : norm_apply_sq_le_of_psd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:51.094073+00:00
-- url     : https://prove2.me/theorems/9afa76f3-f0ba-52b2-a528-4e298cac5a38
-- title:
--   norm apply sq le of psd: norm apply sq le of psd
-- statement:
--   `‖T x‖² ≤ ‖T‖ ⟪T x, x⟫` for a positive semidefinite symmetric operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8654-L8668
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8654-L8668

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace H]

theorem norm_apply_sq_le_of_psd {T : H →L[ℝ] H} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hp : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x : H) : ‖T x‖ ^ 2 ≤ ‖T‖ * ⟪T x, x⟫_ℝ := by sorry
