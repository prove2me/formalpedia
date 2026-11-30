-- Prove2me | Theorems.hex_6a.hex_c8.Thm_re_inner_cayley_deriv
-- name    : re_inner_cayley_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:47.800135+00:00
-- url     : https://prove2.me/theorems/6ac8f809-694c-5617-863d-023fc21e05fb
-- title:
--   re inner cayley deriv: re inner cayley deriv
-- statement:
--   Along a positive path, the derivative of a Cayley eigenvalue `ν`, converted to the phase
--   variable `2 arctan ν`, is `⟪u, A u⟫`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4702-L4739
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4702-L4739

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}

theorem re_inner_cayley_deriv (hW : IsUnit (1 - W))
    (A : E →L[ℂ] E) {u : E} {ν : ℝ} (hu : cayley W u = (ν : ℂ) • u) :
    2 / (1 + ν ^ 2) * RCLike.re ⟪u, ((2 : ℂ) • (star (Ring.inverse (1 - W)) * A *
      Ring.inverse (1 - W))) u⟫_ℂ = RCLike.re ⟪u, A u⟫_ℂ := by sorry
