-- Prove2me | Theorems.hex_66.hex_b4.Thm_UnitaryProducts_Paper_truncation_bits
-- name    : UnitaryProducts.Paper.truncation_bits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:31.737485+00:00
-- url     : https://prove2.me/theorems/66b43e0f-d2a8-516c-8421-097ea886972f
-- title:
--   Paper: truncation bits
-- statement:
--   Support for Example 3.2, bundled with a Duhamel bound for bits: oddness,
--   componentwise error bounds, preservation of Hermiticity and zero entries, an internal
--   max-entry bound, and the operator-norm bound for sparse Hermitian matrices. The product
--   induced by a piecewise-constant truncated path is within $\sqrt2\,s\,2^{-k}T$ of its evolution.
--   `entry_truncation_bounds` retains the pointwise estimates.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L145-L208
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L145-L208

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.truncation_bits (k : ℕ) :
    (∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x) ∧
    (∀ (H : ℝ → 𝕄) (T : ℝ), ∀ t ∈ Icc 0 T, ∀ i j,
      |UnitaryProducts.truncBits k (H t i j).re-(H t i j).re| ≤ ((2:ℝ)^k)⁻¹ ∧
      |UnitaryProducts.truncBits k (H t i j).im-(H t i j).im| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄), A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian → (sparsity s A).1 →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹) ∧
    (∀ (H U : ℝ → 𝕄) (τ : ℕ → ℝ) (G : ℕ → 𝕄) (n s : ℕ), 0 < n →
      (∀ j, 0 < τ j) →
      IsRegulated H 0 (UnitaryProducts.switchTime τ n) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (H t).IsHermitian) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (sparsity s (H t)).1) →
      IsEvolution H U 0 (UnitaryProducts.switchTime τ n) →
      (∀ j < n, ∀ t ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
        (truncation k).2.2.1 (H t) = G j) →
      ‖(piecewiseData ((truncation k).2.2.2 H) 0 (UnitaryProducts.switchTime τ n)).2
        (UnitaryProducts.switchTime τ) G n-U (UnitaryProducts.switchTime τ n)‖ ≤
        Real.sqrt 2*s*((2 : ℝ)^k)⁻¹*UnitaryProducts.switchTime τ n) := by sorry
