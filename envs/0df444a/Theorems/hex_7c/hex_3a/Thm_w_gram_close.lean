-- Prove2me | Theorems.hex_7c.hex_3a.Thm_w_gram_close
-- name    : w_gram_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:49.839532+00:00
-- url     : https://prove2.me/theorems/7c3a1fe4-e98b-56a3-be08-92d60045dc1c
-- title:
--   w gram close: w gram close
-- statement:
--   Gram estimates for the Green potentials of approximants of `a eᵢ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L779-L833
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L779-L833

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

theorem w_gram_close (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {i l : ℕ} (hi : i < m) (hl : l < m) {qi ql : ℂ → ℝ}
    (hqi : qi ∈ testFunctions (ball (0 : ℂ) 1)) (hql : ql ∈ testFunctions (ball (0 : ℂ) 1))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdi : ∫ x in ball (0 : ℂ) 1, (qi x - a x * e i x) ^ 2 ≤ δ ^ 2)
    (hdl : ∫ x in ball (0 : ℂ) 1, (ql x - a x * e l x) ^ 2 ≤ δ ^ 2) :
    |(∫ x in ball (0 : ℂ) 1, gradInner (fderiv ℝ (greenPot qi) x) (fderiv ℝ (greenPot ql) x)) -
        if i = l then μ i else 0| ≤ gramConst A * δ ∧
    |(∫ x in ball (0 : ℂ) 1, a x ^ 2 * greenPot qi x * greenPot ql x) -
        if i = l then μ i ^ 2 else 0| ≤ gramConst A * δ := by sorry
