-- Prove2me | Theorems.hex_c6.hex_d4.Thm_UnitaryProducts_Prose_exists_uniform_hermitian_step_approximation
-- name    : UnitaryProducts.Prose.exists_uniform_hermitian_step_approximation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:38:32.791723+00:00
-- url     : https://prove2.me/theorems/c6d4e2a9-a486-55e6-9c95-13d3043f7f76
-- title:
--   Prose: exists uniform hermitian step approximation
-- statement:
--   Section 2, after Definition 2.1: the endpoint-completed approximation is a Hermitian
--   family when the original is. Partition nodes and the open pieces together cover `[a,b]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L110-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L110-L130

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_uniform_hermitian_step_approximation {H : ℝ → 𝕄} {a b ε : ℝ}
    (hab : a ≤ b) (hH : Regulated H a b)
    (hHh : ∀ t ∈ Icc a b, (H t).IsHermitian) (hε : 0 < ε) :
    ∃ (m : ℕ) (τ c : ℕ → ℝ) (K : ℝ → 𝕄),
      (∀ j, 0 < τ j) ∧ a + switchTime τ m = b ∧
      (∀ j < m, c j ∈ Icc a b) ∧
      (∀ j < m, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
        K t = H (c j)) ∧
      (∀ t ∈ Icc a b, (K t).IsHermitian) ∧
      (∀ t ∈ Icc a b, ‖H t - K t‖ < ε) := by sorry
