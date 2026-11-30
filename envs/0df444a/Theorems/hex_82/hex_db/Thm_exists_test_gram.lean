-- Prove2me | Theorems.hex_82.hex_db.Thm_exists_test_gram
-- name    : exists_test_gram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:55.791972+00:00
-- url     : https://prove2.me/theorems/82db7a20-9308-5812-8961-9b98154befbf
-- title:
--   exists test gram: exists test gram
-- statement:
--   **Approximation step**: test functions whose Gram matrices are close to `diag(μᵢ)` and
--   `diag(μᵢ²)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L837-L908
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L837-L908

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

theorem exists_test_gram (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {j : ℕ} (hjm : j ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : Fin j → ℂ → ℝ, (∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1)) ∧
      (∀ i l, |gramE ψ i l - if i = l then μ i else 0| ≤ η) ∧
      (∀ i l, |gramM a ψ i l - if i = l then μ i ^ 2 else 0| ≤ η) := by sorry
