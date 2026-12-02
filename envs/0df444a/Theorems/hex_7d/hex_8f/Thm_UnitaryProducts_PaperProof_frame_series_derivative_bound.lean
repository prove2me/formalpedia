-- Prove2me | Theorems.hex_7d.hex_8f.Thm_UnitaryProducts_PaperProof_frame_series_derivative_bound
-- name    : UnitaryProducts.PaperProof.frame_series_derivative_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:55.500006+00:00
-- url     : https://prove2.me/theorems/7d8fcc99-9ac6-5238-aab7-a5fdab9cdc41
-- title:
--   Paper Proof: frame series derivative bound
-- statement:
--   Lemma A.3(i) is exactly the general derivative bound with `g=N`.
--   The independent-input form is also used before setting the input to `Ω'`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformDerivativeSeries.lean#L24-L35
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformDerivativeSeries.lean#L24-L35

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_series_derivative_bound [NeZero d]
    {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩd : HasDerivWithinAt Ω Ωd S s) (hDd : HasDerivWithinAt D Dd S s)
    (hu : UniqueDiffWithinAt ℝ S s) (hΩ : (Ω s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) :
    ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) S s‖ ≤
      frameBound w * ‖Dd‖ + 2 * frameLip w * ‖Ωd‖ * ‖D s‖ := by sorry
