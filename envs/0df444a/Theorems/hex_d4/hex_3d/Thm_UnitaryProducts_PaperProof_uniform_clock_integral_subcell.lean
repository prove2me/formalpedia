-- Prove2me | Theorems.hex_d4.hex_3d.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_subcell
-- name    : UnitaryProducts.PaperProof.uniform_clock_integral_subcell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:13.307515+00:00
-- url     : https://prove2.me/theorems/d43ddbb6-9f07-5c71-a8e9-9d2c441a0225
-- title:
--   Paper Proof: uniform clock integral subcell
-- statement:
--   On any part of a centered cell, integrate an even clock profile by the
--   local variable `τ = Ns-j`. The equality includes both rounding ties.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L101-L124
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L101-L124

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.uniform_clock_integral_subcell {N : ℕ} (j : ℤ)
    {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t) {a b : ℝ}
    (hab : a ≤ b) (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    (∫ s in (((j : ℝ) + a) / N)..(((j : ℝ) + b) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * ∫ t in a..b, f t := by sorry
