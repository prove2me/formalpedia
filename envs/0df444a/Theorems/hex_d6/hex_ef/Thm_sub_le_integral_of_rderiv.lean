-- Prove2me | Theorems.hex_d6.hex_ef.Thm_sub_le_integral_of_rderiv
-- name    : sub_le_integral_of_rderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:23:13.477279+00:00
-- url     : https://prove2.me/theorems/d6eff05c-4d59-4d95-8aa1-6641bcdaa776
-- title:
--   sub le integral of rderiv: sub le integral of rderiv
-- statement:
--   The sub le integral of rderiv construction uses the sub le integral of rderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4754-L4773
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4754-L4773

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex

theorem sub_le_integral_of_rderiv {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ x ∈ Ico a b, f' x ≤ g x) :
    f b - f a ≤ ∫ t in a..b, g t := by sorry
