-- Prove2me | Theorems.hex_72.hex_f6.Thm_UnitaryProducts_PaperProof_general_series_bound
-- name    : UnitaryProducts.PaperProof.general_series_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:56.356556+00:00
-- url     : https://prove2.me/theorems/72f6b041-437a-558e-952b-9420b5109d00
-- title:
--   Paper Proof: general series bound
-- statement:
--   Equation `eq:series-bound`, for every power series specified in the appendix.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L298-L314
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L298-L314

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.general_series_bound [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖commutatorSeries c Ω D‖ ≤ scalarSeries c w * ‖D‖ := by sorry
