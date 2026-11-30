-- Prove2me | Theorems.hex_a0.hex_5b.Thm_eigen_formB
-- name    : eigen_formB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:30.904145+00:00
-- url     : https://prove2.me/theorems/a05b5783-0eaf-5cd1-a777-5d14c1b26d7d
-- title:
--   eigen form B: eigen form B
-- statement:
--   The eigen form B construction uses the eigen form B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L746-L770
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L746-L770

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem eigen_formB (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {i l : ℕ} (hi : i < m) (hl : l < m) :
    formB (fun x => a x * e l x) (fun x => a x * e i x) = (if i = l then μ i else 0) ∧
    ∫ x in ball (0 : ℂ) 1, (a x * greenPotD (fun y => a y * e i y) x) *
      (a x * greenPotD (fun y => a y * e l y) x) = if i = l then μ i ^ 2 else 0 := by sorry
