-- Prove2me | Theorems.hex_d0.hex_94.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivWithinAt_comp
-- name    : UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivWithinAt_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:53.645653+00:00
-- url     : https://prove2.me/theorems/d094e9df-f85e-564b-ba1d-81aa838f067f
-- title:
--   Nonnegative Series: has Deriv Within At comp
-- statement:
--   The algebra-valued chain rule for a real parameter, including endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L219-L236
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L219-L236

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
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.PaperProof.NonnegativeSeries.hasDerivWithinAt_comp {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {f : ℝ → A} {fd : A} {S : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f fd S s) (ha : ‖f s‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ algebraSeries c (f t))
      (∑' n, (c n : ℂ) • cubicPowDerivative (f s) fd n) S s := by sorry
