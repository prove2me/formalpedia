-- Prove2me | Theorems.hex_4c.hex_7c.Thm_exists_eigen_gap_below_two_pi
-- name    : exists_eigen_gap_below_two_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:27.538181+00:00
-- url     : https://prove2.me/theorems/4c7c562b-012e-5a25-b73e-95d08aad54eb
-- title:
--   exists eigen gap below two pi: exists eigen gap below two pi
-- statement:
--   At every time `t`, an admissible positive unitary
--   path has no eigenvalue `e^{iθ}` with `θ ∈ (α₁, 2π)` for some `α₁ < 2π`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7086-L7135
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7086-L7135

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_eigen_gap_below_two_pi {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    ∃ α₁ < 2 * Real.pi, ∀ θ ∈ Ioo α₁ (2 * Real.pi), ∀ x : E,
      U t x = exp (θ * I) • x → x = 0 := by sorry
