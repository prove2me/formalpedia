-- Prove2me | Theorems.hex_96.hex_17.Thm_UnitaryProducts_PaperProof_contDiffOn_frameOp
-- name    : UnitaryProducts.PaperProof.contDiffOn_frameOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:42.088955+00:00
-- url     : https://prove2.me/theorems/9617d812-03db-5f44-882d-0b3f26199c39
-- title:
--   Paper Proof: cont Diff On frame Op
-- statement:
--   Continuous differentiability is the general series result with `g=N`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L62-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L62-L68

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.contDiffOn_frameOp [NeZero d] {Ω D : ℝ → 𝕄} {S : Set ℝ} {w : ℝ}
    (hw : w < 2 * π) (hΩ : ∀ s ∈ S, (Ω s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ S), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 1 Ω S) (hcD : ContDiffOn ℝ 1 D S) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (D s)) S := by sorry
