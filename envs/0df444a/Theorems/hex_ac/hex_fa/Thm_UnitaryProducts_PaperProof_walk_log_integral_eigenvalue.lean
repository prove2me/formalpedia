-- Prove2me | Theorems.hex_ac.hex_fa.Thm_UnitaryProducts_PaperProof_walk_log_integral_eigenvalue
-- name    : UnitaryProducts.PaperProof.walk_log_integral_eigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:37.067049+00:00
-- url     : https://prove2.me/theorems/acfa9be5-c9ae-5ee1-9b7a-167431ab3c3f
-- title:
--   Paper Proof: walk log integral eigenvalue
-- statement:
--   Lemma A.2: the principal logarithm integral evaluates to `-iφ` on every
--   phase in the principal turn. This is the scalar verification used by the matrix
--   functional calculus below.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L168-L174
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L168-L174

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

theorem UnitaryProducts.PaperProof.walk_log_integral_eigenvalue {φ : ℝ} (hφ : |φ| < π) :
    (∫ u : ℝ in (0 : ℝ)..1,
      (Complex.exp (-I * (φ : ℂ)) - 1) /
        (1 + (u : ℂ) * (Complex.exp (-I * (φ : ℂ)) - 1))) = -I * (φ : ℂ) := by sorry
