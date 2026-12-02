-- Prove2me | Theorems.hex_b2.hex_bb.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_deriv
-- name    : UnitaryProducts.PaperProof.centeredRemainder_commutator_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:58.785328+00:00
-- url     : https://prove2.me/theorems/b2bb83c4-5aa1-5b2f-931c-a7aac7ea4fa4
-- title:
--   Paper Proof: centered Remainder commutator deriv
-- statement:
--   Lemma A.3, second verification line: substitute the verified derivative
--   of the conjugated input into the double commutator integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L163-L171
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L163-L171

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

theorem UnitaryProducts.PaperProof.centeredRemainder_commutator_deriv (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) =
      -(∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ,
          deriv (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t) σ) := by sorry
