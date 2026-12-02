-- Prove2me | Theorems.hex_d7.hex_bd.Thm_UnitaryProducts_PaperProof_unitary_spectral_decomposition
-- name    : UnitaryProducts.PaperProof.unitary_spectral_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:33.245823+00:00
-- url     : https://prove2.me/theorems/d7bdeb73-d576-58a8-aa75-1c87acafee93
-- title:
--   Paper Proof: unitary spectral decomposition
-- statement:
--   Lemma A.2: a unitary matrix is the sum of its eigenvalues times the
--   spectral projectors. Replacing each eigenvalue by its chosen phase constructs its logarithm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L103-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L103-L108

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
omit [NeZero d]

theorem UnitaryProducts.PaperProof.unitary_spectral_decomposition (U : 𝕄) (hu : star U * U = 1) :
    U = ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
      z • finiteSpectralProjector U z := by sorry
