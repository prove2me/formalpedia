-- Prove2me | Theorems.hex_50.hex_58.Thm_UnitaryProducts_PaperProof_general_series_derivative
-- name    : UnitaryProducts.PaperProof.general_series_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:00.854984+00:00
-- url     : https://prove2.me/theorems/5058f6c2-69d0-5a8d-b9f4-f43eca7ba89f
-- title:
--   Paper Proof: general series derivative
-- statement:
--   Termwise differentiation in equation `eq:series-derivative`, with independent
--   `C¹` generator and input curves and one-sided endpoint derivatives.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L376-L392
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L376-L392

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

theorem UnitaryProducts.PaperProof.general_series_derivative [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩ : HasDerivWithinAt Ω Ωd S s) (hD : HasDerivWithinAt D Dd S s)
    (ha : ‖adL (Ω s)‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ commutatorSeries c (Ω t) (D t))
      (commutatorSeries c (Ω s) Dd + ∑' n, (c n : ℂ) •
        (∑ k ∈ Finset.range n, (adL (Ω s) ^ k)
          (adL Ωd ((adL (Ω s) ^ (n - 1 - k)) (D s))))) S s := by sorry
