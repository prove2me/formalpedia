-- Prove2me | Theorems.hex_4c.hex_1c.Thm_UnitaryProducts_PaperProof_walk_log_pointwise
-- name    : UnitaryProducts.PaperProof.walk_log_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:36.378055+00:00
-- url     : https://prove2.me/theorems/4c1c2356-8e17-539d-91a2-694147bf3005
-- title:
--   Paper Proof: walk log pointwise
-- statement:
--   Pointwise spectral construction in Lemma A.2. Choose each phase in the
--   prescribed interval, then sum those phases times the spectral projectors. The
--   functional calculus proves Hermiticity, the spectral window, and exponentiation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L114-L163
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L114-L163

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

theorem UnitaryProducts.PaperProof.walk_log_pointwise (a w : ℝ)
    (U : 𝕄) (hu : star U * U = 1)
    (harc : ∀ z ∈ spectrum ℂ U,
      ∃ θ ∈ Icc a (a + w), z = Complex.exp (-I * (θ : ℂ))) :
    ∃ H : 𝕄, ∃ hH : H.IsHermitian,
      (∀ i, hH.eigenvalues i ∈ Icc a (a + w)) ∧ evol H 1 = U := by sorry
