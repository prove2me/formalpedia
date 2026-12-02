-- Prove2me | Theorems.hex_9b.hex_52.Thm_UnitaryProducts_Prose_exists_uniform_step_approximation
-- name    : UnitaryProducts.Prose.exists_uniform_step_approximation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:12.909153+00:00
-- url     : https://prove2.me/theorems/9b52b1e5-ff17-5951-9d3a-3dd5000d8739
-- title:
--   Prose: exists uniform step approximation
-- statement:
--   Section 2, after Definition 2.1: a global step approximation, including every partition
--   node. The times are `a + switchTime τ j`; their lengths are positive, and the last is `b`.
--   The matrices on the open pieces are samples of the original family.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L42-L82
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L42-L82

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

theorem UnitaryProducts.Prose.exists_uniform_step_approximation {H : ℝ → 𝕄} {a b ε : ℝ}
    (hab : a ≤ b) (hH : Regulated H a b) (hε : 0 < ε) :
    ∃ (m : ℕ) (τ c : ℕ → ℝ) (K : ℝ → 𝕄),
      (∀ j, 0 < τ j) ∧ a + switchTime τ m = b ∧
      (∀ j < m, c j ∈ Icc a b) ∧
      (∀ j < m, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
        K t = H (c j)) ∧
      (∀ j ≤ m, K (a + switchTime τ j) = H (a + switchTime τ j)) ∧
      (∀ t ∈ Icc a b, ‖H t - K t‖ < ε) := by sorry
