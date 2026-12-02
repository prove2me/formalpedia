-- Prove2me | Theorems.hex_bd.hex_79.Thm_UnitaryProducts_Prose_real_coefficient_apply
-- name    : UnitaryProducts.Prose.real_coefficient_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:38:38.140575+00:00
-- url     : https://prove2.me/theorems/bd79f537-9ed6-555b-8597-7eda015b2382
-- title:
--   Prose: real coefficient apply
-- statement:
--   Section 2, existence paragraph: the continuous real linear operator in
--   `regulated_real_coefficient` acts by exactly the coefficient of the Schrödinger equation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L134-L136
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Preliminaries.lean#L134-L136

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

theorem UnitaryProducts.Prose.real_coefficient_apply (G X : 𝕄) :
    ContinuousLinearMap.mul ℝ 𝕄 (-I • G) X = -I • (G * X) := by sorry
