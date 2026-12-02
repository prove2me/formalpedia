-- Prove2me | Theorems.hex_5c.hex_40.Thm_UnitaryProducts_PaperProof_centered_log_derivatives
-- name    : UnitaryProducts.PaperProof.centered_log_derivatives
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:52.953644+00:00
-- url     : https://prove2.me/theorems/5c40d3da-e400-50cd-a50f-1a4e502d8a63
-- title:
--   Paper Proof: centered log derivatives
-- statement:
--   The second and third lines of the paper's display (A.3): at a point of a centered
--   principal branch, `Λ' = i ∫₀¹ B_u Ũ' B_u du` and
--   `Λ'' = i ∫₀¹ (B_u Ũ'' B_u - 2u B_u Ũ' B_u Ũ' B_u) du`, obtained by differentiating the
--   first line under the integral (`integral_derivative`, `walkLogHessian_identity`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L347-L395
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L347-L395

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

theorem UnitaryProducts.PaperProof.centered_log_derivatives {H Hd V Vd Vdd : ℝ → 𝕄} {Hdd : 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hH : ∀ x ∈ Icc a b, (H x).IsHermitian)
    (hwindow : ∀ x ∈ Icc a b, ‖H x‖ < π)
    (he : ∀ x ∈ Icc a b, evol (H x) 1 = V x)
    (hHd : ∀ x ∈ Ioo a b, HasDerivAt H (Hd x) x)
    (hHdd : HasDerivAt Hd Hdd s)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ContinuousOn Vd (Icc a b))
    (hVdd : ContinuousOn Vdd (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (Vd x) x)
    (hdd : ∀ x ∈ Ioo a b, HasDerivAt Vd (Vdd x) x) :
    Hd s = I • ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * Vd s * walkLogResolvent (V s) t ∧
      Hdd = I • ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * Vdd s * walkLogResolvent (V s) t -
          (2 * t) • (walkLogResolvent (V s) t * Vd s * walkLogResolvent (V s) t *
            Vd s * walkLogResolvent (V s) t) := by sorry
