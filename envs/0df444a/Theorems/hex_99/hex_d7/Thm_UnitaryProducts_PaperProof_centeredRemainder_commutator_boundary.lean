-- Prove2me | Theorems.hex_99.hex_d7.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_boundary
-- name    : UnitaryProducts.PaperProof.centeredRemainder_commutator_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:21:01.078885+00:00
-- url     : https://prove2.me/theorems/99d79e95-e8e5-5feb-8a50-46b2a391c9d3
-- title:
--   Paper Proof: centered Remainder commutator boundary
-- statement:
--   Lemma A.3, third verification line: the inner derivative integral is
--   the conjugation at `τ` minus its value at zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L175-L187
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L175-L187

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centeredRemainder_commutator_boundary (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) =
      -(∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (evol Ω (-τ) * D * evol Ω τ - D)) := by sorry
