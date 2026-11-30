-- Prove2me | Theorems.hex_d0.hex_be.Thm_inner_greenOp
-- name    : inner_greenOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:12.0268+00:00
-- url     : https://prove2.me/theorems/d0bed62b-5d8c-55e5-a83c-969ff267aa91
-- title:
--   inner green Op: inner green Op
-- statement:
--   The inner green Op construction uses the inner green Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6888-L6894
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6888-L6894

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem inner_greenOp (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f g : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ⟪greenOp ha hA f, g⟫_ℝ = ∫ w, (a w * g w) * greenPotD (fun η => a η * f η) w ∂(volume.restrict (ball (0 : ℂ) 1)) := by sorry
