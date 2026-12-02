-- Prove2me | Theorems.hex_70.hex_5a.Thm_UnitaryProducts_PaperProof_ad_power_arbitrary_eigenbasis_entry
-- name    : UnitaryProducts.PaperProof.ad_power_arbitrary_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:44.22417+00:00
-- url     : https://prove2.me/theorems/705a8b82-99cd-5ca8-ae2e-9c32df2008df
-- title:
--   Paper Proof: ad power arbitrary eigenbasis entry
-- statement:
--   Powers of the commutator in any unitary diagonalization, not a selected
--   basis. This makes the basis-independence assertion precise.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/MatrixSeries.lean#L24-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/MatrixSeries.lean#L24-L42

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.ad_power_arbitrary_eigenbasis_entry (Ω E : 𝕄) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ)))
    (n : ℕ) (p q : Fin d) :
    (star (U : 𝕄) * (adL Ω ^ n) E * (U : 𝕄)) p q =
      ((ev p - ev q : ℝ) : ℂ) ^ n * (star (U : 𝕄) * E * (U : 𝕄)) p q := by sorry
