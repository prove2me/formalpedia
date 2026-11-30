-- Prove2me | Theorems.hex_82.hex_e3.Thm_exists_top_eigenvector
-- name    : exists_top_eigenvector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:09.725132+00:00
-- url     : https://prove2.me/theorems/82e3c902-d3d0-57c3-b675-0b0f79e2f9fb
-- title:
--   exists top eigenvector: exists top eigenvector
-- statement:
--   **Top eigenvector** of a compact symmetric operator whose quadratic form takes a positive
--   value.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8673-L8783
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8673-L8783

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

theorem exists_top_eigenvector {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {y₀ : H}
    (hy₀ : 0 < ⟪T y₀, y₀⟫_ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∃ x : H, ‖x‖ = 1 ∧ T x = M • x ∧ ∀ y, ⟪T y, y⟫_ℝ ≤ M * ‖y‖ ^ 2 := by sorry
