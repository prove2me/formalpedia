-- Prove2me | Theorems.hex_72.hex_db.Thm_UnitaryProducts_PaperProof_norm_ad_insertion_le
-- name    : UnitaryProducts.PaperProof.norm_ad_insertion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:07.86155+00:00
-- url     : https://prove2.me/theorems/72db1b1c-cee9-5b72-93a8-6a5302f92afb
-- title:
--   Paper Proof: norm ad insertion le
-- statement:
--   Each individual insertion in the positive-coefficient series of Lemma A.3
--   has the displayed bound, before summing the `n` terms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L74-L97
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L74-L97

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.norm_ad_insertion_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (A D : 𝕄) {n k : ℕ} (hk : k < n) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(ν : ℂ) • ((adL Ω ^ k) (adL A ((adL Ω ^ (n - 1 - k)) D)))‖ ≤
      2 * ν * w ^ (n - 1) * ‖A‖ * ‖D‖ := by sorry
