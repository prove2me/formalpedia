-- Prove2me | Theorems.hex_9e.hex_3d.Thm_UnitaryProducts_Corrector_frameMult_eq_tsum
-- name    : UnitaryProducts.Corrector.frameMult_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:10.546574+00:00
-- url     : https://prove2.me/theorems/9e3d7469-2bbb-514f-ae38-d30aa2451c78
-- title:
--   Corrector: frame Mult eq tsum
-- statement:
--   Partial fractions of the frame multiplier away from all integral resonances: for
--   $x \notin 2\pi\mathbb Z$, $(1 - (x/2)\cot(x/2))/x^2 = \sum_{n \ge 1} 2/(4\pi^2 n^2 - x^2)$,
--   the partial-fraction series of $\mathcal N$. It is Mathlib's `cot_series_rep` rescaled.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/GapDistance.lean#L30-L34
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/GapDistance.lean#L30-L34

module
public import Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameMult_eq_tsum {x : ℝ} (hx : ∀ n : ℤ, x ≠ 2*π*n) :
    frameMult x = ∑' n : ℕ+, 2/(4*π^2*(n : ℝ)^2-x^2) := by sorry
