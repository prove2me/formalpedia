-- Prove2me | Theorems.hex_81.hex_0e.Thm_UnitaryProducts_PaperProof_walk_log_centered_integral
-- name    : UnitaryProducts.PaperProof.walk_log_centered_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:37.916563+00:00
-- url     : https://prove2.me/theorems/810eb139-d1a2-5c00-acc9-bcf5194c5d78
-- title:
--   Paper Proof: walk log centered integral
-- statement:
--   Lemma A.2 after removal of the constant phase: the centered formula
--   `H = i ∫ (W - 1) S_u` is verified on each eigenvalue in the principal turn.
--   The shifted theorem below applies this identity to `H - μ` and `exp(iμ) W`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L212-L219
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L212-L219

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

theorem UnitaryProducts.PaperProof.walk_log_centered_integral {H W : 𝕄}
    (hH : H.IsHermitian) (hn : ‖H‖ < π) (he : evol H 1 = W)
    (hcut : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane) :
    H = I • (∫ u : ℝ in (0 : ℝ)..1, (W - 1) * walkLogResolvent W u) := by sorry
