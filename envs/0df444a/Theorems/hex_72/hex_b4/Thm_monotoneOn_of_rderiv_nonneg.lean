-- Prove2me | Theorems.hex_72.hex_b4.Thm_monotoneOn_of_rderiv_nonneg
-- name    : monotoneOn_of_rderiv_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:12:18.306561+00:00
-- url     : https://prove2.me/theorems/72b45523-1ca5-5e22-bec7-02dc74d45136
-- title:
--   monotone On of rderiv nonneg: monotone On of rderiv nonneg
-- statement:
--   The monotone On of rderiv nonneg construction uses the monotone On of rderiv nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4775-L4785
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4775-L4785

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex

theorem monotoneOn_of_rderiv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hpos : ∀ x ∈ Ico a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by sorry
