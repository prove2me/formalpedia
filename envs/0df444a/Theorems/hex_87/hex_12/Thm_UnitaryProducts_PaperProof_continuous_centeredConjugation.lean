-- Prove2me | Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation
-- name    : UnitaryProducts.PaperProof.continuous_centeredConjugation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:20:24.389376+00:00
-- url     : https://prove2.me/theorems/87127c1a-7e69-5350-ad8d-193580b218c7
-- title:
--   Paper Proof: continuous centered Conjugation
-- statement:
--   The conjugation integrand is continuous on the whole real line.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L90-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean#L90-L92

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

theorem UnitaryProducts.PaperProof.continuous_centeredConjugation (Ω D : 𝕄) :
    Continuous (fun τ : ℝ ↦ evol Ω (-τ) * D * evol Ω τ) := by sorry
