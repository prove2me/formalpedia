-- Prove2me | Theorems.hex_d8.hex_35.Thm_UnitaryProducts_PaperProof_general_series_eigenbasis_entry
-- name    : UnitaryProducts.PaperProof.general_series_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:39.382168+00:00
-- url     : https://prove2.me/theorems/d835b4e2-e70f-5a91-9043-52812d4dca6a
-- title:
--   Paper Proof: general series eigenbasis entry
-- statement:
--   The series and entrywise interpretations of an arbitrary `g` agree in
--   any unitary eigenbasis, as asserted immediately after `eq:series-bound`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L446-L469
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L446-L469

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

theorem UnitaryProducts.PaperProof.general_series_eigenbasis_entry [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = Matrix.diagonal (fun p ↦ (ev p : ℂ)))
    (p q : Fin d) :
    (star (U : 𝕄) * commutatorSeries c Ω D * (U : 𝕄)) p q =
      (scalarSeries c (ev p - ev q) : ℂ) * (star (U : 𝕄) * D * (U : 𝕄)) p q := by sorry
