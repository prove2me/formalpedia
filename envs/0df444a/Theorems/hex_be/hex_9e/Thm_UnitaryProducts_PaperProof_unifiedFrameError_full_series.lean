-- Prove2me | Theorems.hex_be.hex_9e.Thm_UnitaryProducts_PaperProof_unifiedFrameError_full_series
-- name    : UnitaryProducts.PaperProof.unifiedFrameError_full_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:51.068165+00:00
-- url     : https://prove2.me/theorems/be9e6b9d-00f6-50c1-a075-f621f430bbf1
-- title:
--   Paper Proof: unified Frame Error full series
-- statement:
--   `F(A)` in the exact positive-degree indexing used in Lemma A.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L71-L84
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L71-L84

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unifiedFrameError_full_series [NeZero d] (Ω A D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω A D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) •
        (∑ k ∈ Finset.range (n + 1),
          (adL Ω ^ k) (adL A ((adL Ω ^ (n - k)) D))) := by sorry
