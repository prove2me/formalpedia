-- Prove2me | Theorems.hex_4a.hex_9c.Thm_UnitaryProducts_PaperProof_centered_evolDeriv_duhamel
-- name    : UnitaryProducts.PaperProof.centered_evolDeriv_duhamel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:45.575171+00:00
-- url     : https://prove2.me/theorems/4a9cf3f1-4eee-536b-8759-fcc873cade5a
-- title:
--   Paper Proof: centered evol Deriv duhamel
-- statement:
--   Duhamel's formula with the paper's order of the two time arguments.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L36-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L36-L44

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

theorem UnitaryProducts.PaperProof.centered_evolDeriv_duhamel [NeZero d] (Θ Ωd : 𝕄) :
    evolDeriv Θ Ωd = -I • ∫ σ in (0 : ℝ)..1,
      evol Θ σ * Ωd * evol Θ (1 - σ) := by sorry
