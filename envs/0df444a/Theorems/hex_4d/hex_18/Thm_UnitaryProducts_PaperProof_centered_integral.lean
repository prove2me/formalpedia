-- Prove2me | Theorems.hex_4d.hex_18.Thm_UnitaryProducts_PaperProof_centered_integral
-- name    : UnitaryProducts.PaperProof.centered_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:40.77606+00:00
-- url     : https://prove2.me/theorems/4d18dd20-d827-5607-861f-d2beccc31e4d
-- title:
--   Paper Proof: centered integral
-- statement:
--   The centered integral is the selected branch, using the principal scalar
--   identity `Log(exp(iθ)) = iθ` on `|θ| < π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L178-L207
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L178-L207

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centered_integral {H : 𝕄} (hH : H.IsHermitian) (hn : ‖H‖ < π)
    (hcut : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane) :
    walkLogIntegral (evol H 1) = (-I) • H := by sorry
