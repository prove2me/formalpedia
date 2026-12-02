-- Prove2me | Theorems.hex_86.hex_e0.Thm_UnitaryProducts_Prose_circular_phase_inf_le_min
-- name    : UnitaryProducts.Prose.circular_phase_inf_le_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:52.53747+00:00
-- url     : https://prove2.me/theorems/86e06400-7089-5fc8-80a8-a00aef8da68b
-- title:
--   Prose: circular phase inf le min
-- statement:
--   Proof of the spectral comparison, the second inequality of its display: for `θ ≤ φ ≤ θ + 2π`,
--   the
--   integer minimum `min_k |θ - φ + 2πk|` is at most `min {φ - θ, 2π - (φ - θ)}`, from `k = 0`
--   and `k = 1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L545-L555
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L545-L555

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.circular_phase_inf_le_min {θ φ : ℝ} (hθφ : θ ≤ φ) (hφθ : φ - θ ≤ 2 * π) :
    sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ≤ min (φ - θ) (2 * π - (φ - θ)) := by sorry
