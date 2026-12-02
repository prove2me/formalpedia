-- Prove2me | Theorems.hex_60.hex_bd.Thm_UnitaryProducts_Prose_extreme_pair_width
-- name    : UnitaryProducts.Prose.extreme_pair_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:59.141657+00:00
-- url     : https://prove2.me/theorems/60bddbdf-cc15-50e2-9c28-9bc8526c863a
-- title:
--   Prose: extreme pair width
-- statement:
--   the spectral comparison: the least and greatest eigenvalues `l < β < r` are a cross-band pair,
--   and
--   the second term of the display gives `r - l ≤ 2π - Γ(W) ≤ 2π - ϑ`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkBandTransfer.lean#L57-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkBandTransfer.lean#L57-L79

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.extreme_pair_width {A U : 𝕄} (hA : A.IsHermitian) (he : evol A 1 = U)
    {α β ϑ : ℝ} (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ : β < α + 2 * π)
    (hband : ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hcomp : ∃ θ ∈ Ioo β (α + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hϑ : ϑ ≤ Paper.circularGap U α β) :
    (-spectralBottom (-A)) - spectralBottom A ≤ 2 * π - Paper.circularGap U α β ∧
    2 * π - Paper.circularGap U α β ≤ 2 * π - ϑ := by sorry
