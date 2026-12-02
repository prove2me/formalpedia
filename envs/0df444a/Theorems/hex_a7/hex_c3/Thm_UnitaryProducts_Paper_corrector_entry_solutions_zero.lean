-- Prove2me | Theorems.hex_a7.hex_c3.Thm_UnitaryProducts_Paper_corrector_entry_solutions_zero
-- name    : UnitaryProducts.Paper.corrector_entry_solutions_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:51.319774+00:00
-- url     : https://prove2.me/theorems/a7c30f37-fb13-5c47-a0a5-1d0b2695dd2e
-- title:
--   Paper: corrector entry solutions zero
-- statement:
--   Supports the case $x=0$ of the entrywise computation of §4.1: every solution of
--   $Y_{pq}'=\tau D_{pq}$ is $Y_{pq}(\tau)=c+(\tau^2/2)D_{pq}$, so its end values agree.
--
--   Reading the statement against the paper:
--   * `a` is $D_{pq}$ and $c$ is `y 0`.
--
--   The proof follows the paper's: $y-(\tau^2/2)a$ has derivative $0$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L131-L146
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ScalarEntrySolutions.lean#L131-L146

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.corrector_entry_solutions_zero (a : ℂ) (y : ℝ → ℂ)
    (hy : ∀ τ : ℝ, HasDerivAt y ((τ : ℂ) * a) τ) :
    (∀ τ : ℝ, y τ = y 0 + (τ : ℂ) ^ 2 / 2 * a) ∧ y (1 / 2) = y (-1 / 2) := by sorry
